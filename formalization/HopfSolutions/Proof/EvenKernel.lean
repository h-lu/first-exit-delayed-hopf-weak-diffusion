module

public import HopfSolutions.Proof.EvenFactor

/-! Value and derivative of the Volterra kernel after the logarithmic factor is removed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {w : ℂ} {x v t : ℝ}

def K (w : ℂ) (i j : Side) (x : ℝ) := kernelHat w i j x
def Kd (w : ℂ) (i j : Side) (x : ℝ) := kernelD w i j x

lemma K_cont (hw : w ∈ zone) (i j : Side) : ContinuousOn (K w i j) (Icc 0 1) :=
  (kernel_time hw i j).continuousOn.comp Complex.continuous_ofReal.continuousOn
    (fun _ hx => disk_unit hx)
lemma Kd_cont (hw : w ∈ zone) (i j : Side) : ContinuousOn (Kd w i j) (Icc 0 1) :=
  (kernelD_cont hw i j).comp Complex.continuous_ofReal.continuousOn
    (fun _ hx => disk_unit hx)
lemma K_zero (hw : w ∈ zone) (i j : Side) : K w i j 0 = kernel0 := by
  rw [K,Complex.ofReal_zero,kernel_zero hw]

lemma sub_mem (hx : x ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) x) : x-v ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr hv.2,(sub_le_self _ hv.1).trans hx.2⟩
lemma prod_mem (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : x*t ∈ Icc (0:ℝ) x :=
  ⟨mul_nonneg hx.1 ht.1,mul_le_of_le_one_right hx.1 ht.2⟩
lemma prod_lt (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) : x*t ∈ Ico (0:ℝ) 1 :=
  ⟨mul_nonneg hx.1 ht.1.le,(mul_le_of_le_one_left ht.1.le hx.2).trans_lt ht.2⟩

/-- The flag selects the derivative. The final argument is the ratio v/x, kept
separate to give a continuous scaled integrand even at x = 0. -/
def modK (d : Bool) (w : ℂ) (i j : Side) (x v t : ℝ) :=
  J w x v • (if d then Kd w i j (x-v) +
    (ell w*Real.log (1-t)) • K w i j (x-v) else K w i j (x-v))

def link (d : Bool) (w : ℂ) (i j : Side) (x v : ℝ) := modK d w i j x v (v/x)

lemma link_diag (hw : w ∈ zone) (i j : Side) (x : ℝ) : link false w i j x x = kernel0 := by
  simp [link,modK,J_diag,K_zero hw]

lemma modK_value (hw : w ∈ zone) (i j : Side) (t : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) x) :
    ‖modK false w i j x v t‖ ≤ 2 := by
  simp only [modK,Bool.false_eq_true,ite_false,norm_smul]
  exact (mul_le_mul (J_bound hw hx hv) (kernel_bound hw i j (disk_unit (sub_mem hx hv)))
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

lemma modK_bound (d : Bool) (hw : w ∈ zone) (i j : Side) (t : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) x) :
    ‖modK d w i j x v t‖ ≤ 2*(1+logWeight t) := by
  cases d
  · exact (modK_value hw i j t hx hv).trans (by linarith only [logWeight_nn t])
  have hz := disk_unit (sub_mem hx hv)
  have he : ‖ell w*Real.log (1-t)‖ ≤ 0.01474*logWeight t := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (ell_bound hw) (logWeight_nn _)
  simp only [modK,ite_true,norm_smul]
  have ht : ‖(ell w*Real.log (1-t)) • K w i j (x-v)‖ ≤ 0.01474*logWeight t*1.45 := by
    rw [norm_smul]
    exact mul_le_mul he (kernel_bound hw i j hz) (norm_nonneg _) ((norm_nonneg _).trans he)
  apply (mul_le_mul (J_bound hw hx hv) ((norm_add_le ..).trans
    (add_le_add (kernelD_bound hw i j hz) ht)) (norm_nonneg _) (by norm_num)).trans
  linarith only [logWeight_nn t]

lemma modK_param (d : Bool) (i j : Side) (t : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) x) :
    DifferentiableOn ℂ (fun w => modK d w i j x v t) zone := by
  have hz := disk_unit (sub_mem hx hv)
  have he : DifferentiableOn ℂ (fun w => ell w*Real.log (1-t)) zone := by
    unfold ell; fun_prop
  cases d
  · exact (J_param x v).differentiableOn.smul (kernel_param i j hz)
  exact (J_param x v).differentiableOn.smul
    ((kernelD_param i j hz).add (he.smul (kernel_param i j hz)))

lemma link_deriv (hw : w ∈ zone) (i j : Side)
    (hx : x ∈ Ioc (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) x) :
    HasDerivAt (fun y => link false w i j y v) (link true w i j x v) x := by
  have h := kernel_real_deriv hw i j (sub_mem ⟨hx.1.le,hx.2⟩ ⟨hv.1,hv.2.le⟩)
  have hd : HasDerivAt (fun y => K w i j (y-v)) (Kd w i j (x-v)) x := by
    simpa only [one_smul] using! h.scomp x ((hasDerivAt_id' x).sub_const v)
  have ht := (J_deriv w hx.1 hv.2).smul hd
  rw [show link true w i j x v = J w x v • Kd w i j (x-v) +
      (J w x v*(ell w*Real.log (1-v/x))) • K w i j (x-v) by
    simp [link,modK,smul_add,smul_smul]]
  exact ht

end EvenFlow
end DelayedHopf
