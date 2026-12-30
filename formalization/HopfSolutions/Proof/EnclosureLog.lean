module

public import HopfSolutions.Proof.EnclosureBoot

/-! The integrable logarithmic term and the bound for a differentiated history. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


variable {r v A B H c d : ℝ} {w : ℂ} {U : Spectrum}

def logCharge (c d t : ℝ) :=
  0.01474*c*(logWeight t*fWeight t) + 0.01474*d*logWeight t

lemma logCharge_int (r c d : ℝ) :
    IntervalIntegrable (fun v => logCharge c d (v/r)) volume 0 r := by
  apply scale_int r _ (logCharge c d) (fun hr t => by rw [mul_div_cancel_left₀ _ hr])
  exact (logWeight_f_int.const_mul _).add (logWeight_int.const_mul _)

lemma logCharge_exact (r c d : ℝ) :
    (∫ v in (0:ℝ)..r, logCharge c d (v/r)) = r*(0.01474*(c*(9/4)+d)) := by
  rw [scale_integral r _ (logCharge c d) (fun hr t => by rw [mul_div_cancel_left₀ _ hr])]
  unfold logCharge
  rw [integral_add (logWeight_f_int.const_mul _) (logWeight_int.const_mul _),
    integral_const_mul,integral_const_mul,logWeight_integral,logWeight_f_integral,smul_eq_mul]
  ring

lemma deriv_point (hw : w ∈ zone) (hw' : ‖w‖ = 1) (i j : Side)
    (hr : r ∈ Span) (hv : v ∈ Ioo (0:ℝ) r) (hu : Mirror (U v))
    (h : cost 0.687 0.378 (U v) ≤ c*fWeight (v/r)+d) :
    ‖feed true w i j U r v 0‖ ≤ cost 0.028 0.056 (U v) + logCharge c d (v/r) := by
  have hm := Ioo_subset_Icc_self hv
  have hz := EvenFlow.sub_mem hr hm
  have hk : ‖mul (K w i j (r-v)) (U v) 0‖ ≤ c*fWeight (v/r)+d := by
    have hb := zero_conv (full_k hw i j hz) hu
    rw [show (0.756:ℝ)/2 = 0.378 by norm_num] at hb
    exact hb.trans h
  have hk' : ‖mul (Kd w i j (r-v)) (U v) 0‖ ≤ cost 0.028 0.056 (U v) := by
    have hb := zero_conv (kd_bound hw i j hz) hu
    rw [show (0.112:ℝ)/2 = 0.056 by norm_num] at hb
    exact hb
  have hl : ‖ell w*Real.log (1-v/r)‖ ≤ 0.01474*logWeight (v/r) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (ell_bound hw) (logWeight_nn _)
  simp only [feed,link,modK,ite_true,map_smul,map_add,_root_.smul_apply,
    _root_.add_apply,Arc.smul_apply,Arc.add_apply]
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (J_unit hw' hr hm)).trans
  apply (norm_add_le ..).trans
  apply add_le_add hk'
  rw [norm_mul]
  apply (mul_le_mul hl hk (norm_nonneg _) ((norm_nonneg _).trans hl)).trans_eq
  unfold logCharge
  ring

lemma int_bound_open {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l h : ℝ} {f : ℝ → E} {g : ℝ → ℝ} (hl : l ≤ h)
    (hg : IntervalIntegrable g volume l h) (hb : ∀ t ∈ Ioo l h, ‖f t‖ ≤ g t) :
    ‖∫ t in l..h, f t‖ ≤ ∫ t in l..h, g t := by
  rw [integral_open hl,integral_open hl]
  exact norm_integral_le_of_norm_le ((intervalIntegrable_iff_integrableOn_Ioo_of_le hl).mp hg)
    ((ae_restrict_mem measurableSet_Ioo).mono hb)

lemma deriv_history (hw : w ∈ zone) (hw' : ‖w‖ = 1) (i j : Side)
    (u : Trace U) (hr : r ∈ Span) (C : Stock U r A B H) (c d : ℝ)
    (h : ∀ v ∈ Ioo (0:ℝ) r, cost 0.687 0.378 (U v) ≤ c*fWeight (v/r)+d) :
    ‖history true w i j U r 0‖ ≤
      0.028*A+0.056*(B+H)+r*(0.01474*(c*(9/4)+d)) := by
  rw [history,← atMode_apply 0,← (atMode 0).intervalIntegral_comp_comm (feed_int true hw i j u.good hr)]
  have ht := cost_int u hr 0.028 0.056
  have hl := logCharge_int r c d
  apply (int_bound_open hr.1 (ht.add hl) ?_).trans
  · rw [intervalIntegral.integral_add ht hl]
    exact add_le_add (cost_bound u hr C (by norm_num) (by norm_num)) (logCharge_exact r c d).le
  intro t hv
  exact deriv_point hw hw' i j hr hv (u.shape t ⟨hv.1.le,hv.2.le.trans hr.2⟩).sym (h t hv)

end Enclosure
end DelayedHopf
