module

public import HopfSolutions.Proof.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Fourier.AddCircle

/-! A Fourier uniqueness argument for entire functions with the Jacobi multipliers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Theta

open Complex (I)

def mult (τ b z : ℂ) := Complex.exp (-π * I * (τ + 2*(z+b)))

structure Law (τ b : ℂ) (f : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ f
  period : Function.Periodic f 1
  shift : ∀ z, f (z + τ) = mult τ b z * f z

variable {τ b : ℂ} {f g : ℂ → ℂ}

lemma theta_law (h : 0 < τ.im) (b : ℂ) : Law τ b (fun z => jacobiTheta₂ (z+b) τ) where
  diff z := (differentiableAt_jacobiTheta₂_fst (z+b) h).comp z
    ((differentiableAt_id).add_const b)
  period z := by dsimp only; rw [add_right_comm,jacobiTheta₂_add_left]
  shift z := by rw [add_right_comm,jacobiTheta₂_add_left']; rfl

lemma Law.sub_mul (hf : Law τ b f) (hg : Law τ b g) (c : ℂ) :
    Law τ b (fun z => f z - c * g z) where
  diff := hf.diff.sub (hg.diff.const_mul c)
  period z := by dsimp only; rw [hf.period z,hg.period z]
  shift z := by rw [hf.shift,hg.shift]; ring

lemma slide (hd : Differentiable ℂ f) (hp : Function.Periodic f 1) (z : ℂ) :
    (∫ x : ℝ in 0..1, f (z + x)) = ∫ x : ℝ in 0..1, f x := by
  obtain ⟨F,hF⟩ := hd.isExactOn_univ
  have h (z : ℂ) : HasDerivAt (fun t => F (t + 1) - F t) 0 z := by
    have ht := ((hF (z+1) (mem_univ _)).comp_add_const z 1).sub (hF z (mem_univ _))
    rwa [hp z,sub_self] at ht
  have ht (z : ℂ) : (∫ x : ℝ in 0..1, f (z + x)) = F (z+1) - F z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => F (z+x))
      (f' := fun x : ℝ => f (z+x)) (fun x _ =>
        ((hF (z+x) (mem_univ _)).comp_const_add z x).comp_ofReal)
        ((hd.continuous.comp (continuous_const.add Complex.continuous_ofReal)).intervalIntegrable _ _)]
    simp
  rw [ht,is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt)
    (fun x => (h x).deriv) z 0,← ht]
  simp

def basis (n : ℤ) (z : ℂ) := Complex.exp (-2 * π * I * n * z)
def coeff (f : ℂ → ℂ) (n : ℤ) := ∫ x : ℝ in 0..1, basis n x * f x

lemma basis_add (n : ℤ) (z w : ℂ) : basis n (z+w) = basis n z * basis n w := by
  rw [basis,basis,basis,mul_add,Complex.exp_add]

lemma basis_per (n : ℤ) : Function.Periodic (basis n) 1 := by
  intro z
  have he : basis n 1 = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨-n,by push_cast; ring⟩
  rw [basis_add,he,mul_one]

lemma Law.coeff_shift (hf : Law τ b f) (n : ℤ) (z : ℂ) :
    (∫ x : ℝ in 0..1, basis n (z+x) * f (z+x)) = coeff f n := by
  have hd : Differentiable ℂ (basis n) := by unfold basis; fun_prop
  exact slide (hd.mul hf.diff) ((basis_per n).mul hf.period) z

lemma Law.recur (hf : Law τ b f) (n : ℤ) :
    coeff f n = basis n τ * mult τ b 0 * coeff f (n+1) := by
  rw [← hf.coeff_shift n τ,coeff,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [add_comm τ,hf.shift]
  have h : basis n ((x:ℂ)+τ) * mult τ b x =
      basis n τ * mult τ b 0 * basis (n+1) x := by
    simp only [basis,mult,← Complex.exp_add,Int.cast_add,Int.cast_one]
    congr 1
    ring
  rw [← mul_assoc,h,mul_assoc]

lemma Law.all_zero (hf : Law τ b f) (h0 : coeff f 0 = 0) (n : ℤ) : coeff f n = 0 := by
  induction n using Int.induction_on with
  | zero => exact h0
  | succ n ih =>
    rw [hf.recur] at ih
    exact (mul_eq_zero.mp ih).resolve_left (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
  | pred n ih =>
    rw [hf.recur,sub_add_cancel,ih,mul_zero]

lemma Law.vanish (hf : Law τ b f) (h0 : coeff f 0 = 0) (z : ℂ) : f z = 0 := by
  have hp : Function.Periodic (fun x : ℝ => f (z+x)) 1 := by
    intro x
    dsimp only
    rw [Complex.ofReal_add,Complex.ofReal_one,← add_assoc,hf.period]
  let F : C(AddCircle (1:ℝ),ℂ) := ⟨hp.lift, continuous_quot_lift _
    (hf.diff.continuous.comp (continuous_const.add Complex.continuous_ofReal))⟩
  have he (x : ℝ) : F x = f (z+x) := hp.lift_coe x
  have h (n : ℤ) : fourierCoeff F n = 0 := by
    have hmul : basis n z * fourierCoeff F n = coeff f n := by
      rw [← hf.coeff_shift n z,fourierCoeff_eq_intervalIntegral F n 0,zero_add,div_one,
        one_smul,← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [he,fourier_coe_apply,smul_eq_mul,Complex.ofReal_one,div_one,basis_add]
      have hb : Complex.exp (2 * π * I * ((-n:ℤ):ℂ) * x) = basis n x := by
        rw [basis,Int.cast_neg]
        congr 1
        ring
      rw [hb,mul_assoc]
    rw [hf.all_zero h0 n] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.exp_ne_zero _)
  have hz : fourierCoeff F = 0 := funext h
  have hs := hasSum_fourier_series_of_summable (f := F) (hz.symm ▸ summable_zero)
  have hF : F = 0 := hs.unique (by
    apply HasSum.congr_fun hasSum_zero
    intro i
    rw [h]
    exact zero_smul ℂ (fourier (T := 1) i))
  simpa [hF] using (he 0).symm

lemma coeff_sub_mul (hf : Law τ b f) (hg : Law τ b g) (c : ℂ) :
    coeff (fun z => f z - c * g z) 0 = coeff f 0 - c * coeff g 0 := by
  simp only [coeff,basis,Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul]
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul]
  · exact (hf.diff.continuous.comp Complex.continuous_ofReal).intervalIntegrable _ _
  · exact ((hg.diff.continuous.comp Complex.continuous_ofReal).const_mul c).intervalIntegrable _ _

lemma proportional (hf : Law τ b f) (hg : Law τ b g) (hne : ∃ z, g z ≠ 0) :
    ∃ c : ℂ, ∀ z, f z = c * g z := by
  have hn : coeff g 0 ≠ 0 := by
    obtain ⟨z,hz⟩ := hne
    exact fun h => hz (hg.vanish h z)
  let c := coeff f 0 / coeff g 0
  have h : coeff (fun z => f z - c * g z) 0 = 0 := by
    rw [coeff_sub_mul hf hg,show c = coeff f 0 / coeff g 0 from rfl,div_mul_cancel₀ _ hn,sub_self]
  exact ⟨c,fun z => sub_eq_zero.mp ((hf.sub_mul hg c).vanish h z)⟩

end Theta
end DelayedHopf
