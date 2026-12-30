module

public import HopfSolutions.Proof.ArcDistance

/-! Contraction on the closed class of odd spectra. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w z : ℂ} {u v : State} {D : ℝ} {p : Plane}

lemma cubic_diff (a b c x y t : Modes) : cubic a b c - cubic x y t =
    (1/3:ℂ) • (mul (mul b c) (a-x) + mul (mul x c) (b-y) + mul (mul x y) (c-t)) := by
  rw [cubic,cubic,map_sub,map_sub,map_sub,mul_flip b c a,mul_comm' b a,
    mul_flip b c x,mul_comm' b x,mul_flip x c b,mul_flip x c y]
  simp only [smul_sub,smul_add]
  abel

lemma Close.cubic (h : Close u v D) (hu : Ball w u) (hv : Ball w v)
    (hw : w ∈ zone) (L : Test) (i : Side) (hz : z ∈ disk) (hp : p ∈ triangle) :
    ‖L.T (raw u i z p - raw v i z p)‖ ≤ coeff L/3 * (D*‖z‖^2)*squares p := by
  obtain ⟨hx,hy,ht⟩ := coords hp
  have he : p.1 + p.2 + part p = 1 := by unfold part; ring
  have h₁ := h.slot hu hv L i hz hx
    (pair_bound hu hu hw i i.other hz hy ht (by linarith only [hx.1,he]))
  have h₂ := h.slot hu hv L i hz hy
    (pair_bound hv hu hw i i.other hz hx ht (by linarith only [hy.1,he]))
  have h₃ := h.slot hu hv L i.other hz ht
    (pair_bound hv hv hw i i hz hx hy (by linarith only [ht.1,he]))
  rw [raw,raw,cubic_diff,map_smul,map_add,map_add,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (norm_add_le_of_le (norm_add_le_of_le h₁ h₂) h₃)
    (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq (by unfold squares; ring)

lemma Close.term_le (h : Close u v D) (hu : Ball w u) (hv : Ball w v)
    (hw : w ∈ zone) (L : Test) (i : Side) (hz : z ∈ disk) (hp : p ∈ triangle) :
    ‖L.T (term w u i z p - term w v i z p)‖ ≤
      1.02 * (coeff L/3 * (D*‖z‖^2))*squares p := by
  rw [term,term,← smul_sub,map_smul,norm_smul,mul_assoc 1.02]
  exact mul_le_mul ((rate_factor (disk_small hz) (a3_bound hw hp) exp3).val z le_rfl)
    (h.cubic hu hv hw L i hz hp) (norm_nonneg _) (by norm_num)

lemma Close.mean_le (h : Close u v D) (hu : Ball w u) (hv : Ball w v)
    (hw : w ∈ zone) (L : Test) (i : Side) (hz : z ∈ disk) :
    ‖L.T (mean w u i z - mean w v i z)‖ ≤ 1.02 * coeff L/5 * (D*‖z‖^2) := by
  have hi := dir_int (term_cont (w := w) hu.cont i hz)
  have hj := dir_int (term_cont (w := w) hv.cont i hz)
  rw [mean,mean,← integral_sub hi hj,← L.T.integral_comp_comm (show Integrable (fun p => term w u i z p-term w v i z p) dir from hi.sub hj)]
  apply (norm_integral_le_of_norm_le ((dir_int squares_cont.continuousOn).const_mul
    (1.02*(coeff L/3*(D*‖z‖^2)))) (dir_mem.mono fun p hp =>
      h.term_le hu hv hw L i hz hp)).trans_eq
  rw [integral_const_mul,squares_moment]
  ring

lemma Close.step (h : Close u v D) (hu : Ball w u) (hv : Ball w v)
    (hw : w ∈ zone) : Close (step w u) (step w v) (0.96*D) := by
  have hn := h.nn
  refine ⟨by positivity,fun i z hz => ?_,fun i z hz => ?_⟩
  · rw [map_sub,step_P,step_P,← map_sub]
    apply (h.mean_le hu hv hw fundamental i hz).trans
    rw [mul_assoc 0.96]
    exact mul_le_mul_of_nonneg_right (by norm_num [coeff,fundamental]) (by positivity)
  have he := h.mean_le hu hv hw tailTest i hz
  have hb : ‖Arc.high (mean w u i z - mean w v i z)‖ ≤ 1.16*(D*‖z‖^2) :=
    he.trans (mul_le_mul_of_nonneg_right (by norm_num [coeff,tailTest]) (by positivity))
  rw [map_sub,step_high,step_high,← smul_sub,← smul_sub,← map_sub,sub_sub_sub_comm,
    norm_smul,norm_smul,← mul_assoc]
  apply (mul_le_mul (mul_le_mul (channel_bound hw i) (disk_small hz).2.le
    (norm_nonneg _) (by norm_num)) (Q_norm _) (norm_nonneg _) (by norm_num)).trans
  rw [map_sub]
  have ht := (norm_sub_le ..).trans (add_le_add hb (h.high i z hz))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ) ≤ 1/8)) (by norm_num : (0:ℝ) ≤ 1.0001*1.0001)).trans
  linarith only [mul_nonneg hn (sq_nonneg ‖z‖)]

end Arc
end DelayedHopf
