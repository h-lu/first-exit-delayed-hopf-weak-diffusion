module

public import HopfSolutions.Proof.Feed

/-! Uniform control of the incident amplitudes and their variation under spatial translation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DiskFlow


open Carrier Band
open Complex (I)
variable {a : Data} {η k K : ℝ} {z : ℂ}

lemma abs_le_sq (m : ℤ) : |(m:ℝ)| ≤ (m:ℝ)^2 := by
  suffices |m| ≤ m^2 by exact_mod_cast this
  rw [← sq_abs]
  have := abs_nonneg m
  rcases eq_or_ne |m| 0 with h|h
  · simp [h]
  exact le_self_pow₀ (by omega) (by decide)

lemma exponent_le (_hk : 0 < k) (hz : ‖z‖ ≤ k/2) (m : ℤ) :
    G k m * Real.exp ‖(m:ℂ)*z*I‖ ≤ G (k/2) m := by
  rw [G,G,← Real.exp_add,Real.exp_le_exp,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_intCast]
  linarith [mul_le_mul (abs_le_sq m) hz (norm_nonneg _) (sq_nonneg (m:ℝ))]

lemma move_le (hk : 0 < k) (hz : ‖z‖ ≤ k/2) (m : ℤ) :
    G k m * ‖move m z‖ ≤ G (k/2) m := by
  rw [move,Complex.norm_exp]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Complex.re_le_norm _))
    (G_pos _ _).le).trans (exponent_le hk hz m)

lemma change_le (hk : 0 < k) (hz : ‖z‖ ≤ k/2) (m : ℤ) :
    G k m * ‖move m z-1‖ ≤ (2*‖z‖)*(|(m:ℝ)|^1*G (k/2) m) := by
  apply (mul_le_mul_of_nonneg_left (Initial.exp_diff _) (G_pos _ _).le).trans
  have h := mul_le_mul_of_nonneg_left (exponent_le hk hz m)
    (show 0 ≤ 2*‖(m:ℂ)*z*I‖ by positivity)
  rw [mul_left_comm] at h
  apply h.trans_eq
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_intCast]
  ring

lemma feed_bounds (ha : a.Valid) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ X z, ‖z‖ ≤ k →
      ∀ i, ‖feed a η X z i‖ ≤ K ∧
        ‖feed a η X z i-feed a η X 0 i‖ ≤ K*‖z‖ := by
  obtain ⟨r,C,hr,hC,h⟩ := gaussianBands ha
  let A := C * ∑' m, G (r/2) m
  let B := 2*C * ∑' m : ℤ, |(m:ℝ)|^1*G (r/2) m
  refine ⟨r/2,|A|+|B|+1,half_pos hr,by positivity,?_⟩
  filter_upwards [h] with η hη X z hz i
  have he (m) (hm : m ∈ offsets a η) :
      ‖seed a η i m * fourier m X‖ ≤ C*G r m := by
    rw [norm_mul,norm_wave,mul_one]
    exact (hη.2 m hm).1 i
  constructor
  · have hu : A ≤ |A|+|B|+1 := by linarith [le_abs_self A,abs_nonneg B]
    apply le_trans _ hu
    apply (norm_sum_le ..).trans
    refine (Finset.sum_le_sum (g := fun m => C * G (r/2) m) ?_).trans ?_
    · intro m hm
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right (he m hm) (norm_nonneg _)).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (move_le hr hz m) hC.le
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((G_sum (half_pos hr)).sum_le_tsum _
      (fun _ _ => (G_pos _ _).le)) hC.le
  have hu : B ≤ |A|+|B|+1 := by linarith [le_abs_self B,abs_nonneg A]
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (norm_nonneg z))
  rw [feed,feed,← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  refine (Finset.sum_le_sum (g := fun m : ℤ =>
    2*C*‖z‖*(|(m:ℝ)|^1*G (r/2) m)) ?_).trans ?_
  · intro m hm
    rw [← mul_sub,show move m 0 = 1 by simp [move],norm_mul]
    apply (mul_le_mul_of_nonneg_right (he m hm) (norm_nonneg _)).trans
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (change_le hr hz m) hC.le).trans_eq (by ring)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left ((G_moment (half_pos hr) 1).sum_le_tsum _
    (fun _ _ => mul_nonneg (by positivity) (G_pos _ _).le)) (by positivity :
      0 ≤ 2*C*‖z‖)).trans_eq (by unfold B; ring)


def height (u : State) := Clock.speed ‖u .plus‖ ‖u .minus‖

lemma height_cont : Continuous height :=
  Clock.continuous_speed (continuous_apply _ |>.norm) (continuous_apply _ |>.norm)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

lemma height_zero (a : Data) (η : ℝ) (X : Space) :
    height (datum a η X 0) = Clock.S a η X := by
  rw [datum_zero,height,norm_squares,norm_squares]
  rfl

lemma perturbation (ha : a.Valid) {ε : ℝ} (hε : 0 < ε) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ X z, ‖z‖ ≤ k →
      Cap K (feed a η X z) ∧ height (datum a η X z) ≤ Clock.S a η X + ε := by
  obtain ⟨r,C,hr,hC,h⟩ := feed_bounds ha
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:State) (C*C)).uniformContinuousOn_of_continuous
      height_cont.continuousOn) ε hε
  refine ⟨min r (δ/2/(2*C*C)),C,by positivity,hC,?_⟩
  filter_upwards [h] with η hh X z hz
  obtain ⟨hz,ht⟩ := le_min_iff.mp hz
  have hc (w : ℂ) (hw : ‖w‖ ≤ r) : datum a η X w ∈ Metric.closedBall 0 (C*C) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ C*C)).mpr fun i => ?_
    rw [datum,norm_mul,RCLike.norm_conj]
    exact mul_le_mul (hh X w hw i).1 (hh X _ (by rwa [RCLike.norm_conj]) i).1
      (norm_nonneg _) hC.le
  have h0 : ‖(0:ℂ)‖ ≤ r := by simpa using hr.le
  have ht' : dist (datum a η X z) (datum a η X 0) < δ := by
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self hδ)
    refine (pi_norm_le_iff_of_nonneg (half_pos hδ).le).mpr fun i => ?_
    have hu := hh X z hz i
    have hv := hh X (conj z) (by rwa [RCLike.norm_conj]) i
    rw [RCLike.norm_conj] at hv
    rw [Pi.sub_apply,datum,datum,map_zero]
    rw [show ∀ (u v w : ℂ), u * conj v - w * conj w =
        (u-w)*conj v + w*conj (v-w) by intros; rw [map_sub]; ring]
    apply (norm_add_le ..).trans
    simp only [norm_mul,RCLike.norm_conj]
    apply (add_le_add (mul_le_mul hu.2 hv.1 (norm_nonneg _) (by positivity))
      (mul_le_mul (hh X 0 h0 i).1 hv.2 (norm_nonneg _) hC.le)).trans
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*C*C)).mp ht]
  have he := hd _ (hc z hz) _ (hc 0 h0) ht'
  rw [Real.dist_eq,height_zero] at he
  exact ⟨fun i => (hh X z hz i).1,by linarith [(abs_lt.mp he).2]⟩

end DiskFlow
end DelayedHopf
