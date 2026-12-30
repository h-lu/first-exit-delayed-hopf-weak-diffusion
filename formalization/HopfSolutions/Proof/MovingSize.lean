module

public import HopfSolutions.Proof.MovingPoint

/-! Bounds for the coefficient packets with the original constants and radii. -/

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
lemma model_size (h : Point a η χ W V X z p t R r K)
    (hR : 0 < R) (hw : w₁ ∈ Icc 0 (R/2)) (m : ℕ) :
    Each m w₁ (Moving.field a η χ W V X z p t) (2*K*amp r) := by
  intro i j
  exact ((h.size i j).poly hR hw m).trans_eq (by rw [amp,div_eq_mul_inv,mul_assoc])

lemma residual_size (h : Point a η χ W V X z p t R r K)
    (hr : 0 < r) (hR : 0 < R) (hw : w₁ ∈ Icc 0 (R/2)) (m : ℕ) :
    Each m w₁ (Moving.residual a η χ W V X z p t) (2*K*η*amp r^5*Field.weight η r) := by
  intro i j
  apply ((h.residual i j).poly hR hw m).trans_eq
  rw [show amp r^5 = (amp r^2)^2*amp r by ring,amp_sq hr,amp]
  simp only [div_eq_mul_inv,inv_pow]
  ring


lemma speed_size (h : Point a η χ W V X z p t R r K)
    (hr : Range η r) (hR : 0 < R) (hw : w₁ ∈ Ioc 0 (R/2)) (hχ : |χ| ≤ χ₀) (m : ℕ) :
    Each m w₁ (Moving.velocity a η χ W V X z p t) (speedCost a χ₀ (2*K) * amp r^3) := by
  have hf := model_size h hR (Ioc_subset_Icc_self hw) m
  have hg := hf.Gp hw.1 hχ a
  have hp := hf.Fp hw.1 hχ a
  have hs := residual_size h hr.rp hR (Ioc_subset_Icc_self hw) m
  have hK : 0 ≤ 2*K := nonneg_of_mul_nonneg_left (hf.nn hw.1.le) hr.ap
  have hc := (abs_nonneg χ).trans hχ
  have he := hr.ep
  have ha := hr.ap
  let G := (1+χ₀)*(3*(4*(2*K))^2*(8*((1+χ₀)/‖8*a.Λ‖*(2*K)^3)))
  have hG : 0 ≤ G := by unfold G; positivity
  intro i j
  rw [h.system]
  apply (pnorm_add hw.1.le ..).trans
  apply (add_le_add (pnorm_add hw.1.le ..) (hs i j)).trans
  rw [pnorm_scale,Complex.norm_real,Real.norm_of_nonneg he.le]
  apply (add_le_add (add_le_add (hp i j) (mul_le_mul_of_nonneg_left (hg i j) he.le))
    le_rfl).trans
  have h₁ := mul_le_mul_of_nonneg_left (range_factors hr).2 (mul_nonneg (norm_nonneg a.lam) hK)
  have h₂ := mul_le_mul_of_nonneg_left (range_factors hr).1 hG
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul (range_factors hr).1 hr.w1 hr.w0.le
    (pow_pos ha 3).le) hK
  unfold G at h₂
  unfold speedCost
  linarith only [h₁,h₂,h₃]

end Moving
end DelayedHopf
