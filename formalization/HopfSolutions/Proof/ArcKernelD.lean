module

public import HopfSolutions.Proof.ArcKernel

/-! Time derivatives of hatted kernels and bounds in the two components. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w z : ℂ} {x r a d : ℝ}

def kernelD (w : ℂ) (i j : Side) := deriv (kernelHat w i j)

lemma kernel_deriv (hw : w ∈ zone) (i j : Side) (hz : z ∈ disk) :
    HasDerivAt (kernelHat w i j) (kernelD w i j z) z :=
  ((kernel_time hw i j).differentiableAt (disk_open.mem_nhds hz)).hasDerivAt

lemma kernel_real_deriv (hw : w ∈ zone) (i j : Side) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun t : ℝ => kernelHat w i j t) (kernelD w i j x) x := by
  simpa only [one_smul] using! (kernel_deriv hw i j (disk_unit hx)).scomp x
    (show HasDerivAt Complex.ofReal 1 x from Complex.ofRealCLM.hasDerivAt)

lemma kernelD_cont (hw : w ∈ zone) (i j : Side) :
    ContinuousOn (kernelD w i j) disk := ((kernel_time hw i j).deriv disk_open).continuousOn

lemma Rate.component_deriv {f : ℂ → Modes} {v b : Modes} {T : Modes →L[ℂ] Modes}
    (h : Rate r (fun z => T (f z-b)) a d) (hd : 0 ≤ d)
    (hz : ‖z‖ < r) (hf : HasDerivAt f v z) : ‖T v‖ ≤ d := by
  have ht : HasDerivAt (fun z => T (f z-b)) (T v) z :=
    T.hasFDerivAt.comp_hasDerivAt z (hf.sub_const b)
  rw [← ht.deriv]
  exact norm_deriv_le_of_lip' hd
    ((continuous_norm.continuousAt.eventually_lt continuousAt_const hz).mono fun _ hy =>
      h.diff _ hy.le z hz.le)

lemma kernel_center (hw : w ∈ zone) (i j : Side) (hz : z ∈ disk) :
    ‖(kernelHat w i j z-kernel0) 0‖ ≤ 0.020*‖z‖ := by
  rw [← center_norm]
  exact (kernel_cen_rate hw i j (disk_small hz)).val z le_rfl

lemma kernel_off (hw : w ∈ zone) (i j : Side) (hz : z ∈ disk) :
    ‖off (kernelHat w i j z-kernel0)‖ ≤ 0.089*‖z‖ :=
  (kernel_off_rate hw i j (disk_small hz)).val z le_rfl

lemma kernelD_center (hw : w ∈ zone) (i j : Side) (hz : z ∈ disk) :
    ‖kernelD w i j z 0‖ ≤ 0.028 := by
  obtain ⟨r,hl,hr⟩ := exists_between (show ‖z‖ < 1.0001 from hz)
  rw [← center_norm]
  exact (kernel_cen_rate hw i j (r := r) ⟨(norm_nonneg _).trans hl.le,hr⟩).component_deriv
    (by norm_num) hl (kernel_deriv hw i j hz)

lemma kernelD_off (hw : w ∈ zone) (i j : Side) (hz : z ∈ disk) :
    ‖off (kernelD w i j z)‖ ≤ 0.112 := by
  obtain ⟨r,hl,hr⟩ := exists_between (show ‖z‖ < 1.0001 from hz)
  exact (kernel_off_rate hw i j (r := r) ⟨(norm_nonneg _).trans hl.le,hr⟩).component_deriv
    (by norm_num) hl (kernel_deriv hw i j hz)

lemma kernelD_bound (hw : w ∈ zone) (i j : Side) (hz : z ∈ disk) :
    ‖kernelD w i j z‖ ≤ 0.14 := by
  rw [norm_split]
  exact (add_le_add (kernelD_center hw i j hz) (kernelD_off hw i j hz)).trans_eq (by norm_num)

lemma kernel0_center : kernel0 0 = 2/3 := by
  rw [kernel0,smul_apply,square_zero]; norm_num
lemma kernel0_off : off kernel0 = (1/3:ℂ) • twin 2 := by
  rw [kernel0,map_smul,off_square]
lemma kernel0_off_norm : ‖off kernel0‖ = 2/3 := by
  rw [kernel0_off,norm_smul,twin_norm (by decide),norm_div,norm_one,Complex.norm_ofNat]; ring
lemma kernel0_norm : ‖kernel0‖ = 4/3 := by
  rw [norm_split,kernel0_center,kernel0_off_norm,norm_div,Complex.norm_ofNat,Complex.norm_ofNat]; ring

lemma kernel_bound (hw : w ∈ zone) (i j : Side) (hz : z ∈ disk) :
    ‖kernelHat w i j z‖ ≤ 1.45 := by
  apply (norm_le_norm_sub_add _ kernel0).trans
  rw [norm_split,kernel0_norm]
  linarith only [kernel_center hw i j hz,kernel_off hw i j hz,(disk_small hz).2]

end Arc
end DelayedHopf
