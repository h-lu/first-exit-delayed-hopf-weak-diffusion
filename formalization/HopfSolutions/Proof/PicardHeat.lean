module

public import HopfSolutions.Proof.PicardSecond

/-! The eleven eighths gained by the full physical diffusion coefficient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Picard

open Metric Persist
variable {a : Data} {η χ s t r R x y v δ A B C D H K M P : ℝ}
variable {X : Space} {f g : ℂ → ℂ} {u : Trajectory} {z w : ℂ} {n m : ℕ}

variable {d : Frame} {l : Filter Frame} {F G U W V : Family}

lemma heat_regular (a) (hf : Regular l r F) (h : Size l r n F) (hr : R < r) :
    Regular l R (heat a F) :=
  ((hf.twice h hr).mul (power_regular ..)).mul (Regular.fixed ..)

lemma heat_size (a) (hf : Regular l r F) (h : Size l r n F) (hr : R < r) :
    Size l R (n+11) (heat a F) :=
  ((h.second_order hf hr).mul (power_size ..)).right (fixed_size ..)

lemma heat_sub (a) (h : Size l r n (F-G)) (hf : Regular l r F) (hg : Regular l r G)
    (h₁ : Size l r 0 F) (h₂ : Size l r 0 G) (hr : R < r) :
    Size l R (n+11) (heat a F-heat a G) := by
  rw [heat,heat,← sub_mul,← sub_mul]
  exact ((h.second_sub hf hg h₁ h₂ hr).mul (power_size ..)).right (fixed_size ..)

lemma physical_coeff (d : Frame) : (Persist.radius d.η)^2*scale d 11 = eps d.η := by
  have h := d.small.1
  rw [scale_eq,Persist.radius,← Real.rpow_mul_natCast h.le,← Real.rpow_add h,
    show (21/16:ℝ)*(2:ℕ) + (11:ℕ)/8 = (4:ℕ) by norm_num,Real.rpow_natCast]
  rfl

lemma heat_eq (a : Data) (F : Family) (d t z) (hf : AnalyticAt ℂ (F d t) z) :
    heat a F d t z = (eps d.η:ℂ)*coeff a*deriv (deriv (F d t)) z := by
  simp only [heat,Pi.mul_apply,second,dz,power,fixed]
  unfold dz
  rw [deriv_const_mul _ hf.deriv.differentiableAt,← physical_coeff d,
    Complex.ofReal_mul,Complex.ofReal_pow]
  ring

end Picard
end DelayedHopf
