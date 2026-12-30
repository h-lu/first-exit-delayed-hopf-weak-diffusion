module

public import HopfSolutions.Proof.ArcLimit

/-! The normalized odd fixed point on the open disks. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w z : ℂ}

lemma continuous_mul : Continuous (fun p : Modes × Modes => mul p.1 p.2) :=
  (mul.continuous.comp continuous_fst).clm_apply continuous_snd

lemma tendsto_mul {α : Type*} {l : Filter α} {f g : α → Modes} {a b : Modes}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun s => mul (f s) (g s)) l (𝓝 (mul a b)) :=
  (continuous_mul.tendsto (a,b)).comp (hf.prodMk_nhds hg)

lemma mean_limit (hw : w ∈ zone) (i : Side) (hz : z ∈ disk) :
    Tendsto (fun n => mean w (iterate n w) i z) atTop (𝓝 (mean w (hat w) i z)) := by
  refine tendsto_integral_of_dominated_convergence (F := fun n => term w (iterate n w) i z)
    (f := term w (hat w) i z) (μ := dir) (fun _ => 4)
    (fun n => (dir_int (term_cont ((iterate_regular n).ball hw).cont i hz)).aestronglyMeasurable)
    (integrable_const _) (fun n => dir_mem.mono fun _ hp =>
      term_bound ((iterate_regular n).ball hw) hw i hz hp) (dir_mem.mono ?_)
  intro p hp
  obtain ⟨ha,hb,hc⟩ := coords hp
  exact ((tendsto_mul (tendsto_mul (hat_limit hw i (disk_shrink hz ha))
    (hat_limit hw i (disk_shrink hz hb))) (hat_limit hw i.other (disk_shrink hz hc))).const_smul
      (1/3:ℂ)).const_smul (factor (a3 w p) z)

lemma hat_step (hw : w ∈ zone) (i : Side) (hz : z ∈ disk) :
    hat w i z = step w (hat w) i z := by
  have ht : Tendsto (fun n => step w (iterate n w) i z) atTop (𝓝 (hat w i z)) := by
    simpa only [Function.comp_def,iterate_succ] using
      (hat_limit hw i hz).comp (tendsto_add_atTop_nat 1)
  have hm := mean_limit hw i hz
  have hq := (Q.continuous.tendsto _).comp (hm.sub (hat_limit hw i hz))
  exact tendsto_nhds_unique ht (((P.continuous.tendsto _).comp hm).add
    ((hq.const_smul z).const_smul (channel w i)))

lemma hat_zero (hw : w ∈ zone) (i : Side) : hat w i 0 = e := by
  have ht := ((hat_regular.ball hw).rest i (r := 0) (by
    exact ⟨le_rfl,by norm_num⟩)).val 0 (by simp)
  simpa [residual,start,sub_eq_zero] using ht

lemma hat_fundamental (hw : w ∈ zone) (i : Side) (hz : z ∈ disk) :
    P (hat w i z) = P (mean w (hat w) i z) :=
  (congrArg P (hat_step hw i hz)).trans (step_P ..)

lemma hat_high (hw : w ∈ zone) (i : Side) (hz : z ∈ disk) :
    high (hat w i z) = channel w i • (z • Q (mean w (hat w) i z - hat w i z)) :=
  (congrArg high (hat_step hw i hz)).trans (step_high ..)

end Arc
end DelayedHopf
