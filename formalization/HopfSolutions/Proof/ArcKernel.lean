module

public import HopfSolutions.Proof.ArcPairBounds

/-! The four quantitative kernel estimates, first in finite-difference form on the complex disk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w z : ℂ} {r t : ℝ}

lemma pairTerm_cont (hw : w ∈ zone) (i j : Side) (hz : z ∈ disk) :
    ContinuousOn (pairTerm w i j z) (Icc 0 1) := by
  have h := hat_regular.ball hw
  have ht : ContinuousOn (fun t : ℝ => hat w i (t*z)) (Icc (0:ℝ) 1) :=
    (h.cont i).comp (by fun_prop) (fun _ hp => disk_shrink hz hp)
  have hu : ContinuousOn (fun t : ℝ => hat w j (((1-t:ℝ):ℂ)*z)) (Icc (0:ℝ) 1) :=
    (h.cont j).comp (by fun_prop) (fun _ hp => disk_shrink hz (reflect_time hp))
  have hf : Continuous (fun t => factor (a2 w t) z) := by
    have := ent2_cont
    unfold factor a2; fun_prop
  exact hf.continuousOn.smul (continuous_mul.comp_continuousOn (ht.prodMk hu))

lemma pairTerm_bound (hw : w ∈ zone) (i j : Side) (hz : z ∈ disk)
    (ht : t ∈ Icc (0:ℝ) 1) : ‖pairTerm w i j z t‖ ≤ 5 := by
  have h := hat_regular.ball hw
  have a := h.norm_bound hw i (disk_shrink hz ht)
  have b := h.norm_bound hw j (disk_shrink hz (reflect_time ht))
  have c := (rate_factor (disk_small hz) (a2_bound hw ht) exp2).val _ le_rfl
  rw [pairTerm,norm_smul]
  exact (mul_le_mul c ((mul_norm ..).trans (mul_le_mul a b (norm_nonneg _) (by norm_num)))
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

lemma kernel_shape (hw : w ∈ zone) (i j : Side) (hz : z ∈ disk) :
    Shape 0 (kernelHat w i j z) := by
  have h := hat_regular.ball hw
  unfold kernelHat
  apply Shape.scale
  apply shape_int (arc_int (pairTerm_cont hw i j hz))
  exact arc_mem.mono fun t ht =>
    (((h.shape i _ (disk_shrink hz ht)).conv
      (h.shape j _ (disk_shrink hz (reflect_time ht)))).relabel (by decide)).scale _

lemma kernel_time (hw : w ∈ zone) (i j : Side) :
    DifferentiableOn ℂ (kernelHat w i j) disk := by
  apply (differentiableOn_const (c := (1/3:ℂ))).smul
    (diff_average (f := pairTerm w i j) (μ := arcMeasure) disk_open
      (fun _ hz => arc_int (pairTerm_cont hw i j hz)) (integrable_const 5) _
      (arc_mem.mono fun _ ht _ hz => pairTerm_bound hw i j hz ht))
  refine arc_mem.mono fun t ht => ?_
  have hd : DifferentiableOn ℂ (factor (a2 w t)) disk := by unfold factor; fun_prop
  exact hd.smul (diff_mul
    ((hat_regular.time hw i).comp (differentiableOn_id.const_mul (t:ℂ))
      (fun _ hz => disk_shrink hz ht))
    ((hat_regular.time hw j).comp (differentiableOn_id.const_mul ((1-t:ℝ):ℂ))
      (fun _ hz => disk_shrink hz (reflect_time ht))))

lemma kernel_param (i j : Side) (hz : z ∈ disk) :
    DifferentiableOn ℂ (fun w => kernelHat w i j z) zone := by
  apply (differentiableOn_const (c := (1/3:ℂ))).smul
    (diff_average (f := fun w => pairTerm w i j z) (μ := arcMeasure) zone_open
      (fun _ hw => arc_int (pairTerm_cont hw i j hz)) (integrable_const 5) _
      (arc_mem.mono fun _ ht _ hw => pairTerm_bound hw i j hz ht))
  refine arc_mem.mono fun t ht => ?_
  have hd : DifferentiableOn ℂ (fun w => factor (a2 w t) z) zone := by
    unfold factor a2 ell; fun_prop
  exact hd.smul (diff_mul (hat_regular.param i (disk_shrink hz ht))
    (hat_regular.param j (disk_shrink hz (reflect_time ht))))

lemma kernel_zero (hw : w ∈ zone) (i j : Side) : kernelHat w i j 0 = kernel0 := by
  simp [kernelHat,kernel0,pairTerm,prodHat,hat_zero hw,factor]

lemma KTest.kernel (L : KTest) (hw : w ∈ zone) (i j : Side) (hr : Small r) :
    Rate r (fun z => L.T (kernelHat w i j z-kernel0))
      (1/3*((1.011*L.value+1.011*0.0103*2)*r))
      (1/3*(1.011*0.0103*1.0001*L.value+1.011*L.diff+1.011*0.0103*2)) := by
  have hi (z : ℂ) (hz : ‖z‖ ≤ r) :=
    arc_int (pairTerm_cont hw i j (hr.in_disk hz))
  have hj (z : ℂ) (hz : ‖z‖ ≤ r) :
      Integrable (fun t => pairTerm w i j z t-mul e e) arcMeasure :=
    (hi z hz).sub (integrable_const _)
  have ht := Rate.average (μ := arcMeasure) (r := r)
    (f := fun z t => L.T (pairTerm w i j z t - mul e e))
    (fun z hz => L.T.integrable_comp (hj z hz)) (L.valB_int.mul_const r)
    L.difB_int (arc_mem.mono fun _ ht => L.pair_rate hw i j ht hr)
  have hu := ht.scale (1/3:ℂ)
  rw [integral_mul_const,L.valB_eval,L.difB_eval,norm_div,norm_one,Complex.norm_ofNat] at hu
  apply hu.congr
  intro z hz
  rw [L.T.integral_comp_comm (hj z hz),integral_sub (hi z hz) (integrable_const _)]
  simp only [kernelHat,kernel0,← smul_sub,map_smul]
  simp

lemma kernel_cen_rate (hw : w ∈ zone) (i j : Side) (hr : Small r) :
    Rate r (fun z => center (kernelHat w i j z-kernel0)) (0.020*r) 0.028 := by
  apply (cenTest.kernel hw i j hr).mono
  · rw [← mul_assoc]; apply mul_le_mul_of_nonneg_right _ hr.1
    norm_num [cenTest,KTest.value,KTest.lin,KTest.rem]
  norm_num [cenTest,KTest.value,KTest.diff,KTest.lin,KTest.rem]

lemma kernel_off_rate (hw : w ∈ zone) (i j : Side) (hr : Small r) :
    Rate r (fun z => off (kernelHat w i j z-kernel0)) (0.089*r) 0.112 := by
  apply (offTest.kernel hw i j hr).mono
  · rw [← mul_assoc]; apply mul_le_mul_of_nonneg_right _ hr.1
    norm_num [offTest,KTest.value,KTest.lin,KTest.rem]
  norm_num [offTest,KTest.value,KTest.diff,KTest.lin,KTest.rem]

end Arc
end DelayedHopf
