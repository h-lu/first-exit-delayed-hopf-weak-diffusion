module

public import HopfSolutions.Proof.StabilityCoordinate

/-! Derivative of the diffusive flux in the time-dependent real coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Stability

open DampingEnergy LocalPDE Persist Picard
variable {a : Data} {η χ s t r R x y z v δ ε A B C D H K M P c q b m j T : ℝ}
variable {u : Trajectory} {X : Space}
variable {w w' V V' g h e k Z W ξ ζ ω β : ℂ}
variable {U U' Y Y' F F' G G' : ℝ → ℝ → ℂ} {f g₀ h₀ : ℝ → ℂ}

def transport (a : Data) (χ δ : ℝ) (f g₀ : ℝ → ℂ) (x : ℝ) :=
  current a χ (f x) (g₀ x) (LocalPDE.grad δ g₀ x)

def changeRate (a : Data) (χ δ : ℝ) (f g₀ : ℝ → ℂ) (x : ℝ) :=
  production a χ (f x) (g₀ x) (LocalPDE.grad δ f x) (LocalPDE.grad δ g₀ x)+
    current a χ (f x) (g₀ x) (lap δ g₀ x)

lemma transport_deriv (a χ) (hδ : 0 < δ) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g₀) (x) :
    HasDerivAt (transport a χ δ f g₀) (δ⁻¹*changeRate a χ δ f g₀ x) x := by
  have h₀ := chart_scaled χ (deriv_zero hδ hf x) (deriv_zero hδ hg x)
  have hd := (grad_deriv hδ hg x).const_mul (diffusion a)
  rw [mul_smul_comm] at hd
  have h₁ := chart_scaled χ (deriv_zero hδ hf x) hd
  have h₂ := h₀.inner ℝ h₁
  rw [real_inner_smul_left,real_inner_smul_right,inner_add_right,
    add_comm (coord χ (LocalPDE.grad δ f x) _)] at h₂
  convert h₂ using 1
  · rfl
  unfold changeRate production current dot chart
  ring

lemma transport_cont (a χ δ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g₀) :
    Continuous (transport a χ δ f g₀) :=
  (chart_cont χ hf.continuous hg.continuous).inner (chart_cont χ hf.continuous
    (continuous_const.mul (grad_cont hg δ)))


lemma changeRate_cont (a χ δ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g₀) :
    Continuous (changeRate a χ δ f g₀) := by
  have h₁ := grad_cont hf δ
  have h₂ := grad_cont hg δ
  have h₃ : Continuous (lap δ g₀) :=
    (hg.continuous_iteratedDeriv 2 (by norm_num)).const_smul (δ^2)
  have h₄ := chart_cont χ hf.continuous hg.continuous
  have h₅ : Continuous (fun x => (diffusion a)*LocalPDE.grad δ g₀ x) := continuous_const.mul h₂
  exact ((((chart_cont χ hf.continuous h₂).add (chart_cont χ h₁ hg.continuous)).inner
    (chart_cont χ hf.continuous h₅)).add (h₄.inner (chart_cont χ h₁ h₅))).add
      (h₄.inner (chart_cont χ hf.continuous (continuous_const.mul h₃)))

end Stability
end DelayedHopf
