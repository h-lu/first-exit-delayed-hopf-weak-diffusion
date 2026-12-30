module

public import HopfSolutions.Proof.CompareWeight

/-! The exact spatial flux identity for a complex scalar field on a finite interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace LocalPDE

open DampingEnergy
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D M K L l r s t x y R H q h : ℝ}
variable {u v w g f : ℝ → ℂ} {P Q U V : ℝ → ℝ → ℂ} {X : Space} {u₀ : Trajectory}

def grad (δ : ℝ) (u : ℝ → ℂ) (x : ℝ) := δ • deriv u x
def lap (δ : ℝ) (u : ℝ → ℂ) (x : ℝ) := δ^2 • iteratedDeriv 2 u x

lemma grad_deriv (hδ : 0 < δ) (hu : ContDiff ℝ 2 u) (x : ℝ) :
    HasDerivAt (grad δ u) (δ⁻¹ • lap δ u x) x := by
  have hv := (contDiff_succ_iff_deriv (n := 1)).mp hu
  have hz := (hv.2.2.differentiable (by norm_num)) x
  rw [lap,show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,smul_smul,
    show δ⁻¹*δ^2 = δ by field_simp]
  exact hz.hasDerivAt.const_smul δ

lemma deriv_zero (hδ : 0 < δ) (hu : ContDiff ℝ 2 u) (x : ℝ) :
    HasDerivAt u (δ⁻¹ • grad δ u x) x := by
  rw [grad,inv_smul_smul₀ hδ.ne']
  exact (hu.differentiable (by norm_num) x).hasDerivAt

def current (a : Data) (b c : ℝ) (u y z : ℂ) :=
  2*b*c*dot u (diffusion a*y) + b^2*(dot y (diffusion a*y) + dot u (diffusion a*z))

def fluxTerm (a : Data) (δ r : ℝ) (u : ℝ → ℂ) (x : ℝ) :=
  current a (cutoff δ r x) (slope δ x) (u x) (grad δ u x) (lap δ u x)

lemma flux_cont (hu : ContDiff ℝ 2 u) (a : Data) (δ r : ℝ) : Continuous (fluxTerm a δ r u) := by
  have hh : Continuous (grad δ u) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hu).2.2.continuous.const_smul δ
  have hi : Continuous (lap δ u) :=
    (hu.continuous_iteratedDeriv 2 (by norm_num)).const_smul (δ^2)
  have hw := cutoff_cont δ r
  have hd := slope_cont δ
  have hc := hu.continuous
  unfold fluxTerm current dot
  fun_prop

lemma flux_deriv (hδ : 0 < δ) (hu : ContDiff ℝ 2 u) (a : Data) (r x : ℝ) :
    HasDerivAt (fun t => δ * (cutoff δ r t ^ 2 * dot (u t) (diffusion a * grad δ u t)))
      (fluxTerm a δ r u x) x := by
  have h := (deriv_zero hδ hu x).inner ℝ ((grad_deriv hδ hu x).const_mul (diffusion a))
  convert (((cutoff_deriv hδ r x).pow 2).mul h).const_mul δ using 1
  unfold fluxTerm current dot
  simp only [mul_smul_comm,real_inner_smul_left,real_inner_smul_right]
  norm_num
  field_simp
  ring

lemma flux_zero (hδ : 0 < δ) (hu : ContDiff ℝ 2 u) (a : Data) (r : ℝ) :
    (∫ x in -r..r, fluxTerm a δ r u x) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => flux_deriv hδ hu a r t)
    ((flux_cont hu a δ r).intervalIntegrable _ _)]
  simp only [(vanish δ r).1,(vanish δ r).2]
  ring

end LocalPDE
end DelayedHopf
