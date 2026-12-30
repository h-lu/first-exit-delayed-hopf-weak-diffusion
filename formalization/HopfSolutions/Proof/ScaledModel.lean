module

public import HopfSolutions.Proof.ScaledBudget

/-! Taylor norms for the reference model, its residual and its first time derivative. -/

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


lemma Each.one (h : Each m w P B) (hw : 0 ≤ w) :
    Mass m w (duo 1 P) (4*B) := by
  have hh := h.duo_mass hw 1
  norm_num [freq] at hh
  exact hh

lemma Each.three (h : Each m w P B) (hw : 0 ≤ w) :
    Mass m w (duo 3 P) (8*B) := by
  have hh := h.duo_mass hw 3
  norm_num [freq] at hh
  exact hh

lemma Each.radius (h : Each m w P B) (hx : 0 ≤ x) (hw : x ≤ w) : Each m x P B :=
  fun i j => (pnorm_mono _ _ hx hw).trans (h i j)

lemma prod_le (hr : 0 ≤ r) (hf : pnorm m r f ≤ B) (hg : pnorm m r g ≤ C) :
    pnorm m r (Rebuild.times f g) ≤ B*C :=
  (times_le hr m f g).trans (mul_le_mul hf hg (pnorm_nn hr m g) ((pnorm_nn hr m f).trans hf))

lemma Each.third_bound (h : Each m w P B) (hw : 0 ≤ w) (a : Data) (χ : ℝ) :
    Each m w (thirdP a χ P) (‖third a χ‖*B^3) := by
  intro i j
  rw [thirdP,pnorm_scale,coeff_abs]
  exact mul_le_mul_of_nonneg_left
    ((prod_le hw (h i j) (prod_le hw (h i j) (h i.other j.other))).trans_eq (by ring))
    (norm_nonneg _)

lemma range_factors (h : Range η r) :
    η*amp r^5 ≤ amp r^3 ∧ amp r ≤ amp r^3 := by
  constructor
  · calc
      _ = (η*amp r^2)*amp r^3 := by ring
      _ ≤ _ := mul_le_of_le_one_left (pow_pos h.ap _).le
        (by rw [h.ratio]; exact pow_le_one₀ h.fp.le h.f1)
  simpa using h.a_pow (by decide : 1 ≤ 3)

def speedCost (a : Data) (χ₀ K : ℝ) :=
  ‖a.lam‖*K + (1+χ₀)*(4*K)^3 +
  (1+χ₀)*(3*(4*K)^2*(8*((1+χ₀)/‖8*a.Λ‖*K^3))) + 2*K

lemma third_size (hχ : |χ| ≤ χ₀) (a : Data) :
    ‖third a χ‖ ≤ (1+χ₀)/‖8*a.Λ‖ := by
  rw [third,norm_div,norm_neg]
  exact div_le_div_of_nonneg_right (Field.beta_cap hχ) (norm_nonneg _)

lemma model_size (h : Field.PatchData a η χ W v X p t R r K)
    (hR : 0 < R) (hw : w ∈ Icc 0 (R/2)) (m : ℕ) :
    Each m w (Field.coefficients a η χ W v X p t) (2*K*amp r) := by
  intro i j
  exact ((h.size i j).poly hR hw m).trans_eq (by rw [amp,div_eq_mul_inv,mul_assoc])

lemma residual_size (h : Field.PatchData a η χ W v X p t R r K)
    (hr : 0 < r) (hR : 0 < R) (hw : w ∈ Icc 0 (R/2)) (m : ℕ) :
    Each m w (Field.residual a η χ W v X p t) (2*K*η*amp r^5*Field.weight η r) := by
  intro i j
  apply ((h.residual i j).poly hR hw m).trans_eq
  rw [show amp r^5 = (amp r^2)^2*amp r by ring,amp_sq hr,amp]
  simp only [div_eq_mul_inv,inv_pow]
  ring


lemma Each.Fp (h : Each m w P B) (hw : 0 < w) (hχ : |χ| ≤ χ₀) (a : Data) :
    Each m w (Field.Fp a χ P) (‖a.lam‖*B + (1+χ₀)*(4*B)^3) := by
  intro i j
  rw [← carrier_law]
  apply (pnorm_diff hw.le ..).trans
  rw [pnorm_scale,pnorm_scale,coeff_abs,coeff_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _))
    (mul_le_mul (Field.beta_cap hχ)
      (((h.one hw.le).cubic hw).single hw.le _ _) (pnorm_nn hw.le _ _)
      (by linarith [(abs_nonneg χ).trans hχ]))

lemma Each.Gp (h : Each m w P B) (hw : 0 < w) (hχ : |χ| ≤ χ₀) (a : Data) :
    Each m w (Field.Gp a χ P)
      ((1+χ₀)*(3*(4*B)^2*(8*((1+χ₀)/‖8*a.Λ‖*B^3)))) := by
  have ht := (h.third_bound hw.le a χ).mono
    (mul_le_mul_of_nonneg_right (third_size hχ a) (pow_nonneg (h.nn hw.le) 3))
  have hu := ((h.one hw.le).tangent (ht.three hw.le) hw).feed hχ
  intro i j
  rw [← returned]
  exact hu.single hw.le i (lane i j)

lemma speed_size (h : Field.PatchData a η χ W v X p t R r K)
    (hr : Range η r) (hR : 0 < R) (hw : w ∈ Ioc 0 (R/2)) (hχ : |χ| ≤ χ₀) (m : ℕ) :
    Each m w (Field.velocity a η χ W v X p t) (speedCost a χ₀ (2*K) * amp r^3) := by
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
  rw [h.system hR]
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
end Scaled
end DelayedHopf
