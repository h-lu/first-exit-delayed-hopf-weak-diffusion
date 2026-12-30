module

public import HopfSolutions.Proof.EvenFixed

/-! Derivative and initial value of the first equation's zero component. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {w h k : ℂ} {a : Fields} {x : ℝ} {n : ℤ}

lemma source_deriv (hw : w ∈ zone) (h k : ℂ) (i : Side) (hx : x ∈ Interior) :
    HasDerivAt (source false w h k i) (source true w h k i x) x :=
  ((kernel_real_deriv hw .plus .minus (Ioo_subset_Icc_self hx)).const_smul (charge h k i)).add
    ((kernel_real_deriv hw i i (Ioo_subset_Icc_self hx)).const_smul (charge h k i.other/2))

lemma drive_deriv (hw : w ∈ zone) (h k : ℂ) (ha : ContinuousOn a Span)
    (i : Side) (hx : x ∈ Interior) :
    HasDerivAt (drive false w h k a i)
      (drive true w h k a i x + mul kernel0 (component a i x +
        (1/2:ℂ) • component a i.other x)) x := by
  have h₁ := history_deriv hw .plus .minus (component_input ha i) hx
  have h₂ := history_deriv hw i i (component_input ha i.other) hx
  have ht := ((source_deriv hw h k i hx).add h₁).add (h₂.const_smul (1/2:ℂ))
  convert ht using 1
  · rfl
  simp only [drive,map_add,map_smul,smul_add]
  abel

lemma drive_zero (hw : w ∈ zone) (h k : ℂ) (a : Fields) :
    drive false w h k a .plus 0 0 = -init h k := by
  simp [drive,source,kernelAt,K_zero hw,history_zero,kernel0_center,init,charge,Side.other]
  ring

lemma Fixed.balance_deriv (s : Fixed w h k a) (hx : x ∈ Interior) :
    HasDerivAt (fun t => drive false w h k a .plus t 0)
      (G w h k a x + 2/3*(fWeight x:ℂ)*(a x).1) x := by
  have hd := ((atMode 0).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x
    (drive_deriv s.zone h k s.cont .plus hx)
  have he : mul kernel0 (atom 0) = kernel0 := by rw [mul_comm',mul_zero_atom]
  change HasDerivAt (fun t => drive false w h k a .plus t 0)
    ((drive true w h k a .plus x + mul kernel0
      (component a .plus x + (1/2:ℂ) • component a .minus x)) 0) x at hd
  convert hd using 1
  simp only [G,component,real_scale,map_add,map_smul,he,
    Arc.add_apply,Arc.smul_apply,kernel0_center]
  ring

def flux (a : Fields) (x : ℝ) := (-(rho x^2)) • (a x).1

lemma rho_square_deriv (hx : x < 1) :
    HasDerivAt (fun t => -(rho t^2)) (2/3*fWeight x) x := by
  have hd := ((rho_deriv hx).pow 2).neg
  convert hd using 1
  have h := (rho_pos hx).ne'
  rw [fWeight_eq hx.le,gWeight_eq hx.le]
  norm_num
  field_simp

lemma Fixed.flux_deriv (s : Fixed w h k a) (hx : x ∈ Interior) :
    HasDerivAt (flux a) (G w h k a x + 2/3*(fWeight x:ℂ)*(a x).1) x := by
  have hd := (rho_square_deriv hx.2).smul (s.y_deriv hx)
  convert hd using 1
  · rfl
  rw [smul_neg,neg_smul,neg_neg,smul_smul,gWeight_eq hx.2.le,
    mul_inv_cancel₀ (pow_ne_zero _ (rho_pos hx.2).ne'),one_smul,Complex.real_smul]
  push_cast
  ring


lemma Fixed.balance (s : Fixed w h k a) (hx : x ∈ Span) :
    drive false w h k a .plus x 0 = flux a x := by
  let F := fun t => drive false w h k a .plus t 0 - flux a t
  have hc : ContinuousOn F Span :=
    ((atMode 0).continuous.comp_continuousOn
      (drive_cont false s.zone h k s.cont .plus)).sub
      ((rho_cont.pow 2).neg.continuousOn.smul s.cont.fst)
  have hd (y : ℝ) (hy : y ∈ Ioo 0 x) : HasDerivAt F 0 y := by
    have ht : y ∈ Interior := ⟨hy.1,hy.2.trans_le hx.2⟩
    simpa only [sub_self] using! (s.balance_deriv ht).sub (s.flux_deriv ht)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hc.mono (Icc_subset_Icc_right hx.2)) (f' := fun _ => (0:ℂ)) hd intervalIntegrable_const
  have hz : F 0 = 0 := by simp [F,drive_zero s.zone,flux,rho_zero,s.y_zero]
  rw [hz,sub_zero,intervalIntegral.integral_zero] at he
  exact sub_eq_zero.mp he.symm

lemma Fixed.plus_center (s : Fixed w h k a) (hx : x ∈ Below) :
    ((x:ℂ)-symbol 0)*component a .plus x 0 = drive false w h k a .plus x 0 := by
  have ht : x ∈ Span := Ico_subset_Icc_self hx
  rw [s.balance ht,component_center s.shapes ht,show symbol 0 = 1 by norm_num [symbol],
    flux,Complex.real_smul,Complex.real_smul,← mul_assoc,← Complex.ofReal_one,
    ← Complex.ofReal_sub,← Complex.ofReal_mul]
  have he : (x-1)*fWeight x = -(rho x^2) := by
    rw [fWeight_eq hx.2.le,← neg_sub,← rho_cube hx.2.le]
    have := (rho_pos hx.2).ne'
    field_simp
  rw [he]

lemma Fixed.plus (s : Fixed w h k a) (hx : x ∈ Below) (hn : Even n) :
    ((x:ℂ)-symbol n)*component a .plus x n = drive false w h k a .plus x n := by
  rcases eq_or_ne n 0 with rfl|hne
  · exact s.plus_center hx
  have ht := s.plus_off (Ico_subset_Icc_self hx) hn hne
  simpa only [component,Arc.add_apply,rsmul_apply,Arc.smul_apply,atom_apply,
    ite_eq_right hne,mul_zero,zero_add] using ht

end EvenFlow
end DelayedHopf
