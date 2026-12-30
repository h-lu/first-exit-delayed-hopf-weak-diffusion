module

public import HopfSolutions.Proof.EdgeTails

/-! Scaled entrance errors for every center, channel and vertical displacement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Edge

open Passage Taylor Tracks Growth Carrier

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {u : Trajectory} {U : DiskFlow.Pair} {F : Trace} {m d : ℕ} {n : ℤ}
variable {f g : ℤ → ℂ}
open Scaled

lemma start_zero (ha : a.Valid) (hR : 0 < R) (hr : 0 ≤ r) (hv : r ≤ R/2)
    (q : Section.Record a η χ x Y w R K u A F U) (ht : t ∈ strip x Y w)
    (X : Space) (m : ℕ) (i : Channel) :
    pnorm m r (bottom η (entry a η X m F t) i - forced a X i) ≤ 2*(K*η) := by
  apply pbound hR hr hv
  intro d hd
  have hh (s) (hs : s ∈ strip x Y w) := zero_error ha (q.norm s hs).2.2.1 hR X d
  cases i
  · simp only [Pi.sub_apply,bottom,forced,entry,truncate,ite_eq_left hd,initialJet,Channel.coeff,
      id_eq,sub_neg_eq_add]
    exact hh t ht
  simp only [Pi.sub_apply,bottom,forced,entry,truncate,ite_eq_left hd,initialJet,Channel.coeff,
    neg_zero,sub_neg_eq_add]
  have he := hh _ (Section.strip_conj ht)
  rw [← Complex.norm_conj] at he
  simpa only [map_add,map_div₀,map_pow,Complex.conj_ofReal] using he

lemma start_carrier (hs : Shape a b η B F₀) (hρ : Atlas.Size a b.h₀ ρ)
    (hc : Atlas.Cover a η χ W v X F₀ ρ κ C) (hk : 0 < κ)
    (hA : CarrierPair a η χ A) (hW : ContinuedFamily a η χ A W)
    (q : Section.Record a η χ F₀.left (3*a.Y/2) w R K u A F U)
    (hR : 0 < R) (hr : 0 ≤ r) (hv : r ≤ R/2)
    (ht : t ∈ wall a F₀.left F₀.right) (m : ℕ) (i j) :
    pnorm m r (carriers η (entry a η X m F t) i j -
      Field.coefficients a η χ W v X .outer t i j) ≤ 2*(K*η) := by
  have hh (s) (hs' : s ∈ wall a F₀.left F₀.right) (d : ℕ) :
      ‖bandTaylor a η F s X j.sign d / (Real.sqrt η:ℂ) -
        Field.coefficients a η χ W v X .outer s .direct j d‖*R^d ≤ K*η := by
    rw [← agreement hs hρ hc hk hA hW q hs' j]
    exact carrier_error ((q.norm s (Section.wall_strip q.extension.1 hs.height.le hs')).1 j) hR X d
  apply pbound hR hr hv
  intro d hd
  cases i
  · simp only [carriers,entry,truncate,ite_eq_left hd,Pi.sub_apply,lane,initialJet]
    exact hh _ ht d
  have he := hh (conj t) ⟨Passage.mirror ht.1,by rw [Complex.conj_re,ht.2]⟩ d
  have hc' : Field.coefficients a η χ W v X .outer t .reflected j d =
      conj (Field.coefficients a η χ W v X .outer (conj t) .direct j d) :=
    mirror (g := fun x : ℝ => extended a W (X+(x:Space)) (conj t) .direct j) d
  rw [← Complex.norm_conj] at he
  simp only [carriers,entry,truncate,ite_eq_left hd,Pi.sub_apply,lane,initialJet,neg_neg,hc']
  simpa only [map_sub,map_div₀,Complex.conj_ofReal] using he

structure Start (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad) (X : Space)
    (m : ℕ) (t : ℂ) (r K : ℝ) (J : Jet) : Prop where
  central : ∀ i j, pnorm m r (carriers η J i j -
    Field.coefficients a η χ W v X .outer t i j) ≤ K*η
  zero : ∀ i, pnorm m r (bottom η J i - forced a X i) ≤ K*η
  high : ∀ q, Control m r freq (tail q η J) (K*η)

theorem initial (hs : Shape a b η B F₀) (hρ : Atlas.Size a b.h₀ ρ)
    (hc : Atlas.Cover a η χ W v X F₀ ρ κ C) (hk : 0 < κ)
    (hA : CarrierPair a η χ A) (hW : ContinuedFamily a η χ A W)
    (q : Section.Record a η χ F₀.left (3*a.Y/2) w R K u A F U)
    (hR : 0 < R) (hr : 0 ≤ r) (hv : r ≤ R/2)
    (ht : t ∈ wall a F₀.left F₀.right) (m : ℕ) :
    Start a η χ W v X m t r (2*K) (entry a η X m F t) := by
  have hu := Section.wall_strip q.extension.1 hs.height.le ht
  constructor
  · rw [mul_assoc]; exact start_carrier hs hρ hc hk hA hW q hR hr hv ht m
  · rw [mul_assoc]; exact start_zero hs.valid hR hr hv q hu X m
  rw [mul_assoc]
  exact start_tail hs.pos hR hr hv q hu X m

end Edge
end DelayedHopf
