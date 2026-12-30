module

public import HopfSolutions.Proof.HistoryDerivative

/-! An increasing exponential weight in the cubic time coordinate with an explicit Volterra gain. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {x y B : ℝ}

def W (x : ℝ) := Real.exp (3000*(1-rho x))
def kernelWeight (x : ℝ) := gWeight x*W x

lemma W_cont : Continuous W :=
  (continuous_const.mul (continuous_const.sub rho_cont)).rexp
lemma W_pos (x : ℝ) : 0 < W x := Real.exp_pos _
lemma W_zero : W 0 = 1 := by simp [W,rho_zero]
lemma W_mon (h : x ≤ y) (hy : y ≤ 1) : W x ≤ W y := by
  unfold W
  rw [Real.exp_le_exp]
  linarith only [rho_anti h hy]
lemma W_one (hx : x ∈ Span) : 1 ≤ W x := W_zero ▸ W_mon hx.1 hx.2

lemma rho_deriv (hx : x < 1) : HasDerivAt rho (-(1/3)*gWeight x) x := by
  have hd := ((hasDerivAt_id' x).const_sub 1).rpow_const
    (p := 1/3) (Or.inl (sub_pos.mpr hx).ne')
  simpa only [gWeight,show (1/3:ℝ)-1=-(2/3) by norm_num,neg_mul,one_mul] using! hd

lemma W_deriv (hx : x < 1) : HasDerivAt W (1000*kernelWeight x) x := by
  have h := (((rho_deriv hx).const_sub 1).const_mul 3000).exp
  unfold kernelWeight W
  convert h using 1
  ring

lemma fWeight_on : IntegrableOn fWeight Span :=
  (integrableOn_Icc_iff_integrableOn_Ioo ..).mpr fWeight_int
lemma gWeight_on : IntegrableOn gWeight Span :=
  (integrableOn_Icc_iff_integrableOn_Ioo ..).mpr gWeight_int
lemma kernelWeight_on : IntegrableOn kernelWeight Span :=
  gWeight_on.mul_continuousOn W_cont.continuousOn isCompact_Icc

lemma span_int {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : IntegrableOn f Span) (hx : x ∈ Span) : IntervalIntegrable f volume 0 x :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mpr
    (hf.mono_set (fun _ ht => ⟨ht.1.le,ht.2.le.trans hx.2⟩))

lemma gain (hx : x ∈ Span) : (∫ v in (0:ℝ)..x, kernelWeight v) ≤ 0.001*W x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 W_cont.continuousOn
    (fun _ hv => W_deriv (hv.2.trans_le hx.2))
    ((span_int kernelWeight_on hx).const_mul 1000)
  rw [intervalIntegral.integral_const_mul,W_zero] at h
  linarith only [h]

lemma integral_gain {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hx : x ∈ Span) (hB : 0 ≤ B) (hf : ∀ t ∈ Ioo 0 x, ‖f t‖ ≤ B*kernelWeight t) :
    ‖∫ t in (0:ℝ)..x, f t‖ ≤ 0.001*B*W x := by
  rw [integral_open hx.1]
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mp
    (span_int kernelWeight_on hx)
  apply (norm_integral_le_of_norm_le (hi.const_mul B)
    ((ae_restrict_mem measurableSet_Ioo).mono hf)).trans
  rw [integral_const_mul,← integral_open hx.1]
  exact (mul_le_mul_of_nonneg_left (gain hx) hB).trans_eq (by ring)

end EvenFlow
end DelayedHopf
