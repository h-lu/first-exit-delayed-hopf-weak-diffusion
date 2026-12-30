module

public import HopfSolutions.Proof.MovingSize

/-! The translated diagonal is an admissible reference in all central mode estimates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Moving

open Mobile Taylor Metric Passage Atlas Branch Carrier DelayedHopf.Field
variable {a : Data} {b : Setup} {η χ χ₀ B K M A C H s r R x y ε δ κ ρ σ J L : ℝ}
variable {z w c t : ℂ} {φ ψ : ℂ → ℂ} {f g T : ℝ → ℂ} {u v : ℂ → ℝ → ℂ}
variable {S : Set ℂ} {m n d : ℕ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {W₀ : Waves} {W : Space → Factors} {V : Quad} {F₀ : Frame}
variable {U : ℝ → Quad} {P Q E : Packet}
open Mobile.Bend
variable {D : ℝ}
open Tracks Spectral Scaled Modal
open DelayedHopf.Growth hiding amp
open scoped DelayedHopf.Field
variable {w₁ : ℝ}
lemma variation (h : Moving.Interior a η χ W V X z p t (κ*r) r K)
    (hκ : 0 < κ) (hr : 0 < r) (hw : w₁ ∈ Icc 0 (κ*r/2)) (m : ℕ) :
    Each m w₁ (Moving.field a η χ W V X z p t - constant (axis a η χ X z t p))
      ((4/κ+1)*K*amp r*Modal.weight η w₁ r) := by
  intro i j
  have h₁ := h.localData.size i j
  have hR := mul_pos hκ hr
  have hk : 0 ≤ K := by
    have he := (le_div_iff₀ (Real.sqrt_pos.mpr hr)).mp (h₁.nn hR)
    simpa using he
  have hu := h₁.variation hR hw m
  let y := profile a η χ W V X z p t 0 i j
  change pnorm m w₁ (Taylor.coef _ - flat _) ≤ _
  rw [← sub_add_sub_cancel _ (flat y)]
  apply (pnorm_add hw.1 ..).trans
  rw [flat_sub,flat_norm]
  apply (add_le_add hu (h.lead i j)).trans
  have hx := div_nonneg hw.1 hr.le
  have h₀ := (Field.weight_pos hr η).le
  have hA := amp_pos hr
  rw [show 2*w₁/(κ*r) = 2/κ*(w₁/r) by field_simp,show K/Real.sqrt r = K*amp r by rw [amp,div_eq_mul_inv]]
  unfold Modal.weight
  have h₂ := mul_nonneg (mul_nonneg hk hA.le) hx
  have h₃ := mul_nonneg (show 0 ≤ 1/κ*K*amp r by positivity) h₀
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  linarith only [h₂,h₃]

lemma central_data (h : Moving.Interior a η χ W V X z p t (κ*r) r C) (hr : Range η r)
    (hk : 0 < κ) (hw : w₁ ∈ Ioc 0 (κ*r/2)) (hK : 1 ≤ K) (hc : ‖beta χ‖ ≤ K)
    (hC : 0 ≤ C) (h₁ : 2*C ≤ K) (h₂ : (4/κ+1)*C ≤ K) (m : ℕ) :
    Central η χ r w₁ K (Field.distance a η χ X t p) (axis a η χ X z t p) m
      (Moving.field a η χ W V X z p t) := by
  have ha := hr.ap.le
  have hh := Ioc_subset_Icc_self hw
  have ht := add_nonneg hr.w0.le (div_nonneg hh.1 hr.rp.le)
  refine ⟨hr,hw.1,hK,hc,h.diag,h.norm,fun i j => (h.cost i j).trans ?_,
    (model_size h.localData (mul_pos hk hr.rp) hh m).mono
      (mul_le_mul_of_nonneg_right h₁ ha),
    (Moving.variation h hk hr.rp hh m).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₂ ha) ht)⟩
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by linarith only [hC,h₁]) ha

end Moving
end DelayedHopf
