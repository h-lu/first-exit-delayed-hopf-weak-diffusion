module

public import HopfSolutions.Proof.ArcContraction
public import HopfSolutions.Proof.ArcAnalyticIntegral

/-! Separate holomorphy in diffusion and time for the odd Picard iteration. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w z : ℂ} {p : Plane} {u : State} {F : ℂ → State}

lemma term_bound (h : Ball w u) (hw : w ∈ zone) (i : Side)
    (hz : z ∈ disk) (hp : p ∈ triangle) : ‖term w u i z p‖ ≤ 4 := by
  obtain ⟨hx,hy,ht⟩ := coords hp
  have ax := h.norm_bound hw i (disk_shrink hz hx)
  have ay := h.norm_bound hw i (disk_shrink hz hy)
  have at' := h.norm_bound hw i.other (disk_shrink hz ht)
  have ab := (mul_norm ..).trans (mul_le_mul ax ay (norm_nonneg _) (by norm_num))
  have ac := (mul_norm ..).trans (mul_le_mul ab at' (norm_nonneg _) (by norm_num))
  have he := (rate_factor (disk_small hz) (a3_bound hw hp) exp3).val z le_rfl
  rw [term,raw,cubic,norm_smul,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  exact (mul_le_mul he (mul_le_mul_of_nonneg_left ac (by norm_num : (0:ℝ) ≤ 1/3))
    (by positivity) (by norm_num)).trans (by norm_num)

structure Regular (F : ℂ → State) : Prop where
  ball : ∀ {w}, w ∈ zone → Ball w (F w)
  time : ∀ {w}, w ∈ zone → ∀ i, DifferentiableOn ℂ (F w i) disk
  param : ∀ i, ∀ {z}, z ∈ disk → DifferentiableOn ℂ (fun w => F w i z) zone

lemma channel_diff (i : Side) : Differentiable ℂ (fun w => channel w i) := by
  cases i <;> simp only [channel] <;> fun_prop

lemma seed_regular : Regular seed := by
  refine ⟨fun _ => seed_ball _, fun {w} _ i => ?_, fun i {z} _ => ?_⟩
  · unfold seed start; fun_prop
  unfold seed start slope line third
  have := channel_diff i
  have := channel_diff i.other
  fun_prop

lemma diff_mul {S : Set ℂ} {a b : ℂ → Modes}
    (ha : DifferentiableOn ℂ a S) (hb : DifferentiableOn ℂ b S) :
    DifferentiableOn ℂ (fun x => mul (a x) (b x)) S :=
  (mul.comp_differentiableOn ha).clm_apply hb

lemma diff_cubic {S : Set ℂ} {a b c : ℂ → Modes}
    (ha : DifferentiableOn ℂ a S) (hb : DifferentiableOn ℂ b S)
    (hc : DifferentiableOn ℂ c S) :
    DifferentiableOn ℂ (fun x => cubic (a x) (b x) (c x)) S :=
  (differentiableOn_const (c := (1/3:ℂ))).smul (diff_mul (diff_mul ha hb) hc)

lemma Regular.mean_time (h : Regular F) (hw : w ∈ zone) (i : Side) :
    DifferentiableOn ℂ (mean w (F w) i) disk := by
  apply diff_average (f := term w (F w) i) (μ := dir) disk_open
    (fun _ hz => dir_int (term_cont (h.ball hw).cont i hz)) (integrable_const 4) _
    (dir_mem.mono fun _ hp _ hz => term_bound (h.ball hw) hw i hz hp)
  refine dir_mem.mono fun p hp => ?_
  have ht (j) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :=
    (h.time hw j).comp (differentiableOn_id.const_mul (t:ℂ)) (fun _ hz => disk_shrink hz ht)
  have hd : DifferentiableOn ℂ (factor (a3 w p)) disk := by unfold factor; fun_prop
  obtain ⟨ha,hb,hc⟩ := coords hp
  exact hd.smul (diff_cubic (ht i ha) (ht i hb) (ht i.other hc))

lemma Regular.mean_param (h : Regular F) (i : Side) (hz : z ∈ disk) :
    DifferentiableOn ℂ (fun w => mean w (F w) i z) zone := by
  apply diff_average (f := fun w => term w (F w) i z) (μ := dir) zone_open
    (fun w hw => dir_int (term_cont (h.ball hw).cont i hz)) (integrable_const 4) _
    (dir_mem.mono fun _ hp _ hw => term_bound (h.ball hw) hw i hz hp)
  refine dir_mem.mono fun p hp => ?_
  have hd : DifferentiableOn ℂ (fun w => factor (a3 w p) z) zone := by
    unfold factor a3 ell; fun_prop
  obtain ⟨ha,hb,hc⟩ := coords hp
  exact hd.smul (diff_cubic (h.param i (disk_shrink hz ha)) (h.param i (disk_shrink hz hb))
    (h.param i.other (disk_shrink hz hc)))

lemma Regular.next (h : Regular F) : Regular (fun w => step w (F w)) := by
  refine ⟨fun hw => (h.ball hw).step hw,fun {w} hw i => ?_,fun i {z} hz => ?_⟩
  · have hm := h.mean_time hw i
    exact (P.comp_differentiableOn hm).add ((differentiableOn_const (c := channel w i)).smul
      (differentiableOn_id.smul (Q.comp_differentiableOn (hm.sub (h.time hw i)))))
  have hm := h.mean_param i hz
  exact (P.comp_differentiableOn hm).add ((channel_diff i).differentiableOn.smul
    ((differentiableOn_const (c := z)).smul (Q.comp_differentiableOn (hm.sub (h.param i hz)))))

end Arc
end DelayedHopf
