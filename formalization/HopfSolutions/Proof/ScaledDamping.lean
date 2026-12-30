module

public import HopfSolutions.Proof.ScaledPath

/-! Uniform damping of the high angular rows by finite-sum comparison. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Scaled

open Passage Tracks Growth Spectral Carrier

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}


variable {U₀ V₀ : ℂ → Jet} {F : Frame} {G : Trace} {I : Set ℝ} {s u : ℝ} {c : ℂ}
variable {T D : ℝ → Jet} {L M A₀ : ℝ}

structure HighLaw (a : Data) (η χ : ℝ) (X : Space) (m : ℕ)
    (z : ℂ) (I : Set ℝ) (q : Bool) (T D : ℝ → Jet) : Prop where
  vanishes : ∀ s ∈ I, ∀ i n, ¬high q n → T s i n = 0
  short : ∀ s ∈ I, Short m (T s)
  evolve : ∀ s ∈ I, ∀ i n, high q n → ∀ d, d ≤ m →
    HasDerivWithinAt (fun y => T y i n d)
      (Growth.principal a η χ X m (along z 1 s) i n * T s i n d +
        (spaceTerm a η i n (T s i n) d + D s i n d)) I s

def bandSize (b : Setup) (η : ℝ) (F : Frame) (T : ℝ → Jet) (i : Channel)
    (S : Finset ℤ) (s : ℝ) :=
  ∑ n ∈ S, freq n * pnorm (bigDegree b η) (F.rad b η s) (T s i n)

lemma damped {f : ℝ → ℝ} (hc : ContinuousOn f (Icc x y)) (hxy : x ≤ y)
    (h₀ : f x ≤ K) (ha : 0 < L) (hb : M ≤ L*K)
    (h : ∀ s ∈ Icc x y, Support f (Icc x y) s (-L*f s + M)) : f y ≤ K := by
  apply compare_le hc (continuousOn_const (c := K)) h₀ hxy 0
  intro s hs hg
  exact ⟨_,_,h s (Ioc_subset_Icc_self hs),hasDerivWithinAt_const ..,
    by linarith only [hb,mul_le_mul_of_nonneg_left hg.le ha.le]⟩

namespace Route
variable (h : Route a b η χ χ₀ B X F G U₀ V₀ u z 1 I)
include h

lemma tails (q : Bool) :
    HighLaw a η χ X (bigDegree b η) z I q
      (fun s => tail q η (U₀ (along z 1 s))) (fun s => loadPart η χ q (U₀ (along z 1 s))) :=
  ⟨fun _ _ _ _ hn => by funext d; simp [tail,hn],
    fun _ hs => tail_short (h.short hs) _ _,fun _ hs i _ hn _ hd => h.tail_D hs hn hd i⟩

lemma high_support (hs : s ∈ I) (hl : HighLaw a η χ X (bigDegree b η) z I q T D)
    (i : Channel) (hn : high q n) :
    Support (fun y => pnorm (bigDegree b η) (F.rad b η y) (T y i n)) I s
      (-(a.p/η) * pnorm (bigDegree b η) (F.rad b η s) (T s i n) +
         pnorm (bigDegree b η) (F.rad b η s) (D s i n)) := by
  have he := h.slice.room.ep
  have hp := h.slice.room.valid.p_pos
  have hh := high_rate h.slice.room (h.slice.time _ (h.triangle_at hs)).2 χ X
    (bigDegree b η) i hn.2
  have hd : 2 ≤ |(n:ℝ)| := by exact_mod_cast hn.2
  have hu : (4:ℝ) ≤ (n:ℝ)^2 := by nlinarith [sq_abs (n:ℝ)]
  apply (compare_row (U := fun y => T y i n) h.slice.room hs (fun _ hy => h.right hy)
    (hl.short s hs i n) (hl.evolve s hs i n hn)).le
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_right _ (pnorm_nn (h.Rpos hs).le _ _)
  apply hh.trans
  rw [← neg_div η a.p,div_le_div_iff_of_pos_right he]
  linarith only [mul_le_mul_of_nonneg_left hu hp.le]

end Route


namespace Route
variable (h : Route a b η χ χ₀ B X F G U₀ V₀ u z 1 I)
include h

lemma band_support (hs : s ∈ I) (hl : HighLaw a η χ X (bigDegree b η) z I q T D)
    (i : Channel) (S : Finset ℤ) (hS : ∀ n ∈ S, high q n)
    (hd : Control (bigDegree b η) (F.rad b η s) freq (D s) M) :
    Support (bandSize b η F T i S) I s (-(a.p/η)*bandSize b η F T i S s+M) := by
  have hh (n) (hn : n ∈ S) := (h.high_support hs hl i (hS n hn)).const_mul (freq_pos n).le
  apply (Support.sum hh).le
  apply le_trans _ (add_le_add le_rfl (hd i S))
  rw [bandSize,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  unfold line
  exact le_of_eq (by ring)

omit h in
lemma band_cont (hl : HighLaw a η χ X (bigDegree b η) z I q T D)
    (i : Channel) (S : Finset ℤ) (hS : ∀ n ∈ S, high q n) :
    ContinuousOn (bandSize b η F T i S) I := by
  apply continuousOn_finsetSum
  intro n hn
  exact continuousOn_const.mul (pnorm_cont _ (rad_cont ..).continuousOn
    fun d hd _ hs => (hl.evolve _ hs _ _ (hS n hn) d hd).continuousWithinAt)
end Route

lemma Route.damp (h : Route a b η χ χ₀ B X F G U₀ V₀ u z 1 (Icc x y))
    (hxy : x ≤ y) (hl : HighLaw a η χ X (bigDegree b η) z (Icc x y) q T D)
    (hx : Control (bigDegree b η) (F.rad b η x) freq (T x) K)
    (hd : ∀ s ∈ Icc x y, Control (bigDegree b η) (F.rad b η s) freq (D s) M)
    (hk : K ≤ H) (hm : M ≤ a.p/η*H) :
    Control (bigDegree b η) (F.rad b η y) freq (T y) H := by
  intro i S
  let S' := S.filter (high q)
  have hS : ∀ n ∈ S', high q n := fun n hn => (Finset.mem_filter.mp hn).2
  have hh := damped (Route.band_cont (F := F) hl i S' hS) hxy ((hx i S').trans hk)
    (div_pos h.slice.room.valid.p_pos h.slice.room.ep) hm
    (fun s hs => h.band_support hs hl i S' hS (hd s hs))
  change bandSize b η F T i S y ≤ H
  apply le_trans _ hh
  apply le_of_eq
  symm
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro n hn ht
  rw [hl.vanishes y ⟨hxy,le_rfl⟩ i n (fun w => ht (Finset.mem_filter.mpr ⟨hn,w⟩)),
    pnorm_zero,mul_zero]
end Scaled
end DelayedHopf
