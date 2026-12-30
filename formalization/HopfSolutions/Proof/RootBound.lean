module

public import HopfSolutions.Proof.Arguments

/-! Uniform estimates for the inverse and both logarithms, including the limit of coalescing inputs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Hyperbolic

def cube (x : ℝ) := Real.rpow x (1/3)

lemma cube_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ cube x := Real.rpow_nonneg h _

lemma cube_pos {x : ℝ} (h : 0 < x) : 0 < cube x := Real.rpow_pos_of_pos h _

lemma cube_le {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : cube x ≤ cube y :=
  Real.rpow_le_rpow hx h (by norm_num)

lemma le_cube {x : ℝ} (hx : 0 < x) (h : x ≤ 1) : x ≤ cube x := by
  simpa [cube] using Real.rpow_le_rpow_of_exponent_ge hx h (by norm_num : (1:ℝ)/3 ≤ 1)

lemma cube_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cube (x*y) = cube x * cube y := Real.mul_rpow hx hy

lemma cube_pow {x : ℝ} (h : 0 ≤ x) : cube (x^3) = x := by
  simpa [cube,one_div] using Real.pow_rpow_inv_natCast h (show (3:ℕ) ≠ 0 by decide)

lemma cube_zero : Tendsto (fun z : ℂ => cube ‖z‖) (𝓝 0) (𝓝 0) := by
  have ht := (Real.continuousAt_rpow_const 0 (1/3) (Or.inr (by norm_num))).tendsto
  simpa [cube,Function.comp_def,Real.zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0)] using
    ht.comp (show Tendsto (fun z : ℂ => ‖z‖) (𝓝 0) (𝓝 0) by simpa using
      (continuous_norm.continuousAt (x := (0:ℂ))).tendsto)

lemma root_estimate : ∀ᶠ w in 𝓝[Complex.slitPlane] 0,
    ‖root w‖ ≤ cube 12 * cube ‖w‖ := by
  have hu : Tendsto (unit3 ∘ root) (𝓝[Complex.slitPlane] 0) (𝓝 1) :=
    unit3_zero ▸ (unit3_analytic.continuousAt.tendsto.comp root_zero)
  have hl := hu.norm.eventually (lt_mem_nhds (show (1:ℝ)/2 < ‖(1:ℂ)‖ by norm_num))
  filter_upwards [hl,self_mem_nhdsWithin] with w hw hm
  have he := congrArg norm ((f_eq (root w)).symm.trans (root_right hm))
  rw [norm_mul,norm_div,norm_pow] at he
  norm_num at he
  change 1/2 < ‖unit3 (root w)‖ at hw
  have hh : ‖root w‖ ^ 3 ≤ 12 * ‖w‖ := by
    nlinarith [mul_nonneg (show 0 ≤ ‖root w‖^3 by positivity) (sub_nonneg.mpr hw.le)]
  have h := cube_le (by positivity) hh
  rwa [cube_pow (norm_nonneg _),cube_mul (by norm_num) (norm_nonneg _)] at h

lemma log_uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ w in 𝓝[Complex.slitPlane] 0, ∀ i : Side,
      ‖root w‖ < π/4 ∧ ‖Complex.log (ratioAt i (root w))‖ < π/4 ∧
      ratioAt i (root w) ≠ 0 ∧ ‖Complex.log (ratioAt i (root w))‖ ≤ K * cube ‖w‖ := by
  obtain ⟨k,hk,hp⟩ := log_bound .plus
  obtain ⟨l,hl,hm⟩ := log_bound .minus
  let K := (k+l) * cube 12
  have hK : 0 < K := mul_pos (add_pos hk hl) (cube_pos (by norm_num))
  refine ⟨K,hK,?_⟩
  have hπ : 0 < π/4 := by positivity
  have hlim := root_zero.norm
  rw [norm_zero] at hlim
  have hu : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i : Side, ratioAt i z ≠ 0 := by
    filter_upwards [(ratioAt_diff .plus).continuousAt.eventually_ne (by simp : ratioAt .plus 0 ≠ 0),
      (ratioAt_diff .minus).continuousAt.eventually_ne (by simp : ratioAt .minus 0 ≠ 0)]
      with z h1 h2 i
    cases i <;> assumption
  have hb := (hlim.const_mul (k+l))
  rw [mul_zero] at hb
  filter_upwards [hlim.eventually (gt_mem_nhds hπ),root_zero.eventually hu,
    hb.eventually (gt_mem_nhds hπ),root_estimate,root_zero.eventually hp,root_zero.eventually hm]
    with w hr hn he hs h1 h2 i
  have ha : ‖Complex.log (ratioAt i (root w))‖ ≤ (k+l) * ‖root w‖ := by
    rw [add_mul]
    cases i
    · exact h1.trans (le_add_of_nonneg_right (by positivity))
    · exact h2.trans (le_add_of_nonneg_left (by positivity))
  refine ⟨hr,ha.trans_lt he,hn i,ha.trans ?_⟩
  unfold K
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

theorem uniform_correction {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d in 𝓝 (0:ℂ),
    ∀ b T : ℝ, 0 < b → ∀ v ∈ slit T, ‖arg b T v‖ ≤ C * ‖d‖ →
      ∀ i : Side, ‖logarithm b T i v - Slit.ell 6 T v‖ ≤ K * cube ‖d‖ := by
  obtain ⟨K,hK,h⟩ := log_uniform
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨K * cube C,mul_pos hK (cube_pos hC),?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (div_pos he hC)]
    with d hd b T hb v hv hc i
  rw [Metric.mem_ball,dist_zero_right,lt_div_iff₀ hC,mul_comm] at hd
  obtain ⟨hr,hl,hn,hb'⟩ := hε ⟨by rw [Metric.mem_ball,dist_zero_right]; exact hc.trans_lt hd,
    arg_mem hb hv⟩ i
  have ha := exp_eq_small ((exp_correction hb hv i).trans (Complex.exp_log hn).symm)
    (phase_control hb hv i hr hl)
  rw [ha,mul_assoc,← cube_mul hC.le (norm_nonneg _)]
  exact hb'.trans (mul_le_mul_of_nonneg_left (cube_le (norm_nonneg _) hc) hK.le)

end Hyperbolic
end DelayedHopf
