module

public import HopfSolutions.Proof.DependStep

/-! Holomorphic dependence of a characteristic integral with a fixed dissipative kernel. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Dependence

open Tracks Cells Passage Metric
variable {a : Data} {b : Setup} {x y s t r k c L M C D A B K R T η χ : ℝ}
variable {z w ξ : ℂ} {i : Channel} {n : ℤ} {d m : ℕ} {u v : Jet} {S : Set ℂ}
variable {U V G : ℂ → Jet} {f g : ℂ → ℤ → ℂ}

variable {q : ℂ → Coeff} {E W : ℂ → Path} {Y : Set ℂ}
def update (a : Data) (x : ℝ) (q : ℂ → Coeff) (E : ℂ → Path) : Map :=
  fun z => ((q z).plain (E z)).step a x

structure DataOn (a : Data) (x y c K : ℝ) (m : ℕ) (S : Set ℂ) (q : ℂ → Coeff)
    (E : ℂ → Path) : Prop where
  region : IsOpen S
  size : ∀ z ∈ S, Size a x y (q z) c K
  degree : ∀ z, (q z).m = m
  heat : ∀ z, (q z).heat = (q 0).heat
  trace : ∀ z ∈ S, ∀ i n d, ContinuousOn (fun t => E z t i n d) (wall a x y)
  start : ∀ t ∈ wall a x y, Hol S (fun z => E z t)
  source : ∀ Y ⊆ S, IsOpen Y → ∀ M : ℝ, ∀ U : ℂ → Jet, Hol Y U → (∀ z ∈ Y, Bound (U z) M) →
    ∀ t ∈ triangle a x y, Hol Y (fun z => (q z).load t (U z))

namespace DataOn
variable (h : DataOn a x y c K m S q E)
include h

lemma cont (hz : z ∈ S) (hu : Good (triangle a x y) U) (i n d) :
    ContinuousOn (fun t => update a x q E z U t i n d) (triangle a x y) :=
  out_cont (h.size z hz).valid (velocity_slope (h.size z hz).valid i n) _
    (h.trace z hz i n d) ((q z).load_cont hu i n d)

lemma hol (ha : a.Valid) (hs : Y ⊆ S) (ho : IsOpen Y) (hu : ∀ z ∈ Y, Inside a x y M (W z))
    (hh : ∀ t ∈ triangle a x y, Hol Y (fun z => W z t))
    (ht : ξ ∈ triangle a x y) : Hol Y (fun z => update a x q E z (W z) ξ) := by
  intro i n d
  have hv := velocity_slope ha i n
  let p := (q 0).heat i n
  let l (z t : ℂ) := (q z).load t (W z t) i n d
  let f (z : ℂ) := loadTerm (velocity a i n) p (l z) ξ
  have he (z : ℂ) : update a x q E z (W z) ξ i n d =
      Tracks.kernel p ξ.re x * E z (along ξ (velocity a i n) x) i n d +
        ∫ r in x..ξ.re, f z r := by
    simp only [update,Problem.step,Coeff.plain,h.heat z,out,Tracks.drive]
    rfl
  simp_rw [he]
  refine (((h.start _ (foot hv ht) i n d).mono hs).const_mul _).add
    (integral (f := f) (K := Tracks.factor K M m*freq n*M*sqTail n+K*sqTail n)
      ho ht.1 ?_ ?_ ?_)
  · intro r hr
    have hj := hv.back ht hr
    exact (h.source Y hs ho M _ (hh _ hj) (fun z hz => (hu z hz).2 _ hj) _ hj i n d).const_mul _
  · intro z hz
    exact load_cont hv ht ((q z).load_cont (hu z hz).1 i n d) p
  intro z hz r hr
  have hj := hv.back ht hr
  have hk := h.size z (hs hz)
  have hp : 0 < p.re := by
    dsimp only [p]
    rw [← h.heat z]
    exact (mul_pos hk.damp (sq_pos_of_pos (freq_pos n))).trans_le (hk.re i n)
  have hb := load_size hk hj ((hu z hz).2 _ hj) i n d
  rw [h.degree] at hb
  unfold f loadTerm
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Tracks.kernel_bound hp.le hr.2)).trans hb
end DataOn


namespace DataOn
variable {q : ℂ → Coeff} {E W : ℂ → Path}

theorem solution (h : DataOn a x y c K m S q E) (h₀ : 0 ∈ S)
    (hd : 0 ≤ D) (hp : 0 ≤ A) (he : ∀ z ∈ S, ∀ t ∈ wall a x y, Bound (E z t) A)
    (hg : ∀ z ∈ S, Good (triangle a x y) (W z))
    (hf : ∀ z ∈ S, Exact a x y y (q z) (E z) (W z))
    (hw : ∀ z ∈ S, ∀ t ∈ triangle a x y, Weak (W z t) D)
    (ht : ξ ∈ triangle a x y) : Hol S (fun z => W z ξ) := by
  let M := A+amount K D m/c
  let k := rate c (Tracks.factor K (M+1) m)
  have ha := h.size 0 h₀
  have hm : 0 < M := add_pos_of_nonneg_of_pos hp (div_pos (amount_pos ha.pos hd _) ha.damp)
  have hs : Scheme a x y k M S (update a x q E) W := by
    refine ⟨h.region,hm,rate_nn ha.damp _,hg,?_,?_,fun z hz _ hu => h.cont hz hu.1,
      ?_,fun _ hY ho _ hu hh _ ht => h.hol ha.valid hY ho hu hh ht⟩
    · intro z hz
      have hj := hf z hz
      rw [Exact,slab_full] at hj
      exact hj
    · intro z hz w h₁ t h₂
      have hj := step_decay (h.size z hz) hd (he z hz) (hw w h₁) h₂
      rw [h.degree] at hj
      exact hj
    intro z hz U V hu hv B hB
    have hj := step_half (h.size z hz) (E z) hu hv hB
    rw [h.degree] at hj
    exact hj
  exact hs.solution ht
end DataOn
end Dependence
end DelayedHopf
