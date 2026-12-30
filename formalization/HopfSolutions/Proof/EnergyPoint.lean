module

public import HopfSolutions.Proof.HeatStrong
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Pointwise dissipation for the physical cubic, uniform on each bounded phase interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DampingEnergy

open Heat


abbrev dot (x y : ℂ) : ℝ := inner ℝ x y

lemma dot_mul (u c : ℂ) : inner ℝ u (c*u) = c.re * ‖u‖^2 := by
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  change (c * u * conj u).re = _
  rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.mul_re]
  rw [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

def diffusion (a : Data) : ℂ := a.R - Complex.I*a.D

lemma diffusion_re (a : Data) : (diffusion a).re = a.R := by simp [diffusion]

def lower (s χ : ℝ) (u f : ℂ) : ℂ :=
  ((s:ℂ)-Complex.I)*u + -beta χ * (‖u‖^2:ℝ) * u + f

lemma lower_dot (s χ : ℝ) (u f : ℂ) :
    dot u (lower s χ u f) = s * ‖u‖^2 - ‖u‖^4 + dot u f := by
  rw [lower, dot,inner_add_right,inner_add_right,dot_mul,dot_mul]
  simp only [beta, dot,Complex.sub_re,Complex.ofReal_re,Complex.I_re,sub_zero,Complex.mul_re,
    Complex.neg_re,Complex.ofReal_im,Complex.add_re,Complex.one_re]
  ring

variable {a : Data}

lemma lower_estimates (ha : a.Valid) (χ₀ : ℝ) :
    ∃ A ≥ (1:ℝ), ∀ s ∈ a.window, ∀ χ : ℝ, |χ| ≤ χ₀ → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ X : Space, ∀ u : ℂ,
        let r := lower s χ u ((η:ℂ)^2 * forcing a X)
        dot u r ≤ A*(1+‖u‖^2) - ‖u‖^4 ∧ ‖r‖^2 ≤ A*(1+‖u‖^2+‖u‖^6) := by
  let F := ‖source a ha‖
  let H := a.T + 3
  let B := 1 + |χ₀|
  let A := 3*(H^2+B^2+F^2)+4
  have hA : 1 ≤ A := by unfold A; nlinarith [sq_nonneg H,sq_nonneg B,sq_nonneg F]
  refine ⟨A,hA,fun s hs χ hχ η he he' X u => ?_⟩
  let f := (η:ℂ)^2 * forcing a X
  have hf : ‖f‖ ≤ F := by
    unfold f
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg he.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ he.le he')).trans
      ((source a ha).norm_coe_le_norm X)
  have hs' : ‖(s:ℂ)-Complex.I‖ ≤ H := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,← le_sub_iff_add_le,abs_le]
    unfold H
    constructor <;> linarith [hs.1,hs.2,ha.p_lt_one,ha.T_pos]
  have hb : ‖beta χ‖ ≤ B := by
    refine (norm_add_le (1:ℂ) (Complex.I*χ)).trans ?_
    rw [norm_one,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add_right (hχ.trans (le_abs_self _)) _
  constructor
  · have h1 := (le_abs_self (dot u f)).trans (abs_real_inner_le_norm u f)
    have h2 := mul_le_mul_of_nonneg_left hf (norm_nonneg u)
    have h3 : F^2 ≤ A := by unfold A; nlinarith [sq_nonneg H,sq_nonneg B,sq_nonneg F]
    have h4 : 3 ≤ A := by unfold A; nlinarith [sq_nonneg H,sq_nonneg B,sq_nonneg F]
    rw [lower_dot]
    change _ + dot u f ≤ _
    nlinarith [sq_nonneg (‖u‖-F),mul_le_mul_of_nonneg_right
      (show s+1 ≤ A by linarith [hs.2,ha.p_lt_one]) (sq_nonneg ‖u‖)]
  have hu : ‖lower s χ u f‖ ≤ H*‖u‖ + B*‖u‖^3 + F := by
    unfold lower
    refine norm_add_le_of_le (norm_add_le_of_le ?_ ?_) hf
    · rw [norm_mul]; gcongr
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ B * ‖u‖^2 * ‖u‖ := by gcongr
      _ = _ := by ring
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
  calc
    _ ≤ 3*((H*‖u‖)^2 + (B*‖u‖^3)^2 + F^2) := by
      nlinarith [sq_nonneg (H*‖u‖-B*‖u‖^3),sq_nonneg (H*‖u‖-F),sq_nonneg (B*‖u‖^3-F)]
    _ ≤ _ := by
      unfold A
      ring_nf
      apply sub_nonneg.mp
      ring_nf
      positivity

end DampingEnergy
end DelayedHopf
