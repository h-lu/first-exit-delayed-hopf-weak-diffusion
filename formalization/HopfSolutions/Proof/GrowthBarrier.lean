module

public import HopfSolutions.Proof.GrowthVariation

/-! Common exponential majorant for finite partial sums. The exponent is independent of the degree and of the moment cutoff. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Growth

open Tracks Passage Spectral

variable {x y t s r a' b' c A B C D L M : ℝ} {I : Set ℝ} {f g ρ : ℝ → ℝ}
variable {u : ℝ → ℂ} {z v w : ℂ} {m k d : ℕ} {i : Channel} {n : ℤ}
variable {P Q H : ℕ → ℂ} {U V : ℝ → ℕ → ℂ} {u₀ v₀ w₀ : Jet}
variable {a : Data} {b : Setup} {η χ χ₀ : ℝ} {X : Space} {F : Frame}
variable {S : Set ℂ} {J W : ℂ → Jet} {T : Finset ℤ} {p : ℤ → ℝ}

def amp (χ₀ : ℝ) := 6+96*(1+χ₀)
def factor (χ₀ η x t : ℝ) := Real.exp (amp χ₀/η*(t-x))
def Major (b : Setup) (η χ₀ : ℝ) (F : Frame) (S : Set ℂ) (W : ℂ → Jet) (L B : ℝ) :=
  ∀ z ∈ S, Control (bigDegree b η) (F.rad b η z.re) (cap L) (W z) (B*factor χ₀ η F.left z.re)

def Starts (a : Data) (b : Setup) (η : ℝ) (F : Frame) (W : ℂ → Jet) (A : ℝ) :=
  ∀ z ∈ wall a F.left F.right,
    JetBound (bigDegree b η) (F.rad b η F.left) A (W z)

lemma amp_pos (hp : 0 ≤ χ₀) : 0 < amp χ₀ := by unfold amp; positivity

lemma factor_d (B χ₀ η x t : ℝ) :
    HasDerivAt (fun s => B*factor χ₀ η x s) (amp χ₀/η*(B*factor χ₀ η x t)) t := by
  have h := ((((hasDerivAt_id' t).sub_const x).const_mul (amp χ₀/η)).exp).const_mul B
  convert h using 1 <;> simp only [factor,mul_one]
  ring

lemma factor_pos (χ₀ η x t : ℝ) : 0 < factor χ₀ η x t := Real.exp_pos _

namespace Variation
variable (h : Variation a b η χ χ₀ X F S J W)
include h
lemma phase_nn : 0 ≤ χ₀ := (abs_nonneg _).trans h.phase

lemma sector (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 1 ≤ L) (ha : Starts a b η F W A)
    (hb : Major b η χ₀ F S W L B) (hz : z ∈ S) (hv : Slope a v)
    (ht : ∀ n ∈ T, velocity a i n = v) :
    part (bigDegree b η) (F.rad b η z.re) (cap L) T (W z) i ≤
      (A+B/8)*factor χ₀ η F.left z.re := by
  let f := fun s => part (bigDegree b η) (F.rad b η s) (cap L) T (W (along z v s)) i
  let g := fun s => (A+B/8)*factor χ₀ η F.left s
  have hx := (h.back.sub hz).1
  have hg (t : ℝ) : HasDerivAt g (amp χ₀/η*g t) t := factor_d ..
  have h₀ : f F.left ≤ g F.left := by
    have hh := part_le (h.room.radius_pos F (hx.trans (h.back.sub hz).2.1)).le (cap_le L)
      (ha _ (foot hv (h.back.sub hz))) T i
    apply hh.trans
    simpa only [g,factor,sub_self,mul_zero,Real.exp_zero,mul_one] using
      (le_add_of_nonneg_right (by positivity : 0 ≤ B/8) : A ≤ _)
  have hf := h.part_cont hz hv (cap L) T i
  suffices f z.re ≤ g z.re by simpa [f,g] using this
  apply compare_le hf (fun t _ => (hg t).continuousAt.continuousWithinAt) h₀ hx (6/η)
  intro t hs _
  have hu := h.back.stays hz hv (Ioc_subset_Icc_self hs)
  have hp := h.phase_nn
  have he := h.room.ep
  have hw := h.tangent_part hu hL (hb _ hu) T i
  rw [hv.re] at hw
  have hh := h.part_support hz (Ioc_subset_Icc_self hs) ht (cap_one hL)
  have hk := mul_le_mul_of_nonneg_left hw (show 0 ≤ (4*(1+χ₀))/η by positivity)
  refine ⟨_,_,hh,(hg t).hasDerivWithinAt,?_⟩
  unfold g amp
  have hq := mul_nonneg hA (factor_pos χ₀ η F.left t).le
  have ht' := mul_nonneg (show 0 ≤ (96*(1+χ₀))/η by positivity) hq
  simp only [div_eq_mul_inv] at hk ht' ⊢
  linarith only [hk,ht']
end Variation


namespace Variation
variable (h : Variation a b η χ χ₀ X F S J W)
include h
lemma improve (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 1 ≤ L) (ha : Starts a b η F W A)
    (hb : Major b η χ₀ F S W L B) : Major b η χ₀ F S W L (2*A+B/4) := by
  intro z hz i T
  have h₁ := h.sector (i := i) (T := T.erase 0) hA hB hL ha hb hz (one_slope h.room.valid)
    (fun n hn => by simp [velocity,(Finset.mem_erase.mp hn).1])
  have h₂ := h.sector (i := i) (T := {0}) hA hB hL ha hb hz
    (velocity_slope h.room.valid i 0) (fun n hn => by rw [Finset.mem_singleton.mp hn])
  apply le_trans _ ((add_le_add h₁ h₂).trans_eq (by ring :
    (A+B/8)*factor χ₀ η F.left z.re + (A+B/8)*factor χ₀ η F.left z.re =
      (2*A+B/4)*factor χ₀ η F.left z.re))
  unfold part
  rw [Finset.sum_singleton]
  by_cases ht : (0:ℤ) ∈ T
  · rw [Finset.sum_erase_add _ _ ht]
    exact le_rfl
  rw [Finset.erase_eq_of_notMem ht]
  exact le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (cap_one hL 0))
    (pnorm_nn (h.at_radius hz).le _ _))

lemma major_exists (hL : 1 ≤ L) : ∃ M ≥ (0:ℝ), Major b η χ₀ F S W L M := by
  obtain ⟨D,hD,hd⟩ := h.var.bounded
  let m := bigDegree b η
  let R := max (F.rad b η F.left) 0
  let V := ∑ j ∈ Finset.range (m+1), R^j
  have hR : 0 ≤ R := le_max_right ..
  have hV : 0 ≤ V := Finset.sum_nonneg (fun _ _ => by positivity)
  have hl := zero_le_one.trans hL
  have hm := Cells.totalMass_pos
  have hn : 0 ≤ L*D*V*Cells.totalMass := by positivity
  refine ⟨_,hn,?_⟩
  intro z hz i T
  have hx := (h.back.sub hz).1
  have hr := h.at_radius hz
  have hu : F.rad b η z.re ≤ R := by
    have hh := rad_drop F b η h.room.spare hx
    exact (le_trans (le_add_of_nonneg_right (mul_nonneg (mul_pos h.room.Rpos h.room.ep).le
      (sub_nonneg.mpr hx))) hh).trans (le_max_left ..)
  apply le_trans _ (le_mul_of_one_le_right hn (Real.one_le_exp_iff.mpr
    (mul_nonneg (div_pos (amp_pos h.phase_nn) h.room.ep).le (sub_nonneg.mpr hx))))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Cells.sqTail_sum.sum_le_tsum T (fun _ _ => (Cells.sqTail_pos _).le)) (by positivity :
      0 ≤ L*D*V))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have ht := Cells.sqTail_pos n
  have hv : pnorm m (F.rad b η z.re) (W z i n) ≤ D*Cells.sqTail n*V := by
    apply (pnorm_mono _ _ hr.le hu).trans
    unfold V pnorm
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hd z hz i n j) (pow_nonneg hR _)
  exact (mul_le_mul (min_le_left L (freq n)) hv (pnorm_nn hr.le _ _) hl).trans_eq (by ring)
end Variation

end Growth
end DelayedHopf
