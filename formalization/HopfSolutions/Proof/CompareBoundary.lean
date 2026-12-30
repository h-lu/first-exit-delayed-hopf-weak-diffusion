module

public import HopfSolutions.Proof.CompareEvolution

/-! A one-sided trace inequality with a freely chosen coefficient on the gradient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace LocalPDE

open DampingEnergy
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D M K L l r s t x y R H q h : ℝ}
variable {u v w g f : ℝ → ℂ} {P Q U V : ℝ → ℝ → ℂ} {X : Space} {u₀ : Trajectory}

lemma grad_cont (hu : ContDiff ℝ 2 u) (δ : ℝ) : Continuous (grad δ u) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp hu).2.2.continuous.const_smul δ

def outward (δ r q : ℝ) (u : ℝ → ℂ) (x : ℝ) :=
  -2*q*(cutoff δ r x * slope δ x * ‖u x‖^2 + motion δ r u (grad δ u) x)

lemma trace_deriv (hδ : 0 < δ) (hu : ContDiff ℝ 2 u) (r q x : ℝ) :
    HasDerivAt (fun t => -q*δ*density δ r u t) (outward δ r q u x) x := by
  have hd := deriv_zero hδ hu x
  have hh := hd.inner ℝ hd
  simp only [real_inner_self_eq_norm_sq] at hh
  convert (((cutoff_deriv hδ r x).pow 2).mul hh).const_mul (-q*δ) using 1
  · rfl
  unfold outward motion dot
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm (grad δ u x)]
  norm_num
  field_simp
  ring

lemma outward_cont (hu : ContDiff ℝ 2 u) (δ r q : ℝ) : Continuous (outward δ r q u) := by
  have hd := cutoff_cont δ r
  have hh := slope_cont δ
  have hf := hu.continuous
  have hg := motion_cont hf (grad_cont hu δ) δ r
  unfold outward
  fun_prop

lemma trace_eq (hδ : 0 < δ) (hu : ContDiff ℝ 2 u) (r q : ℝ) :
    (∫ x in (0:ℝ)..r, outward δ r q u x) = q*δ*density δ r u 0 := by
  have hc := outward_cont hu δ r q
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => trace_deriv hδ hu r q x)
    (hc.intervalIntegrable _ _)]
  simp only [density,(vanish δ r).2]
  ring

lemma trace_one {u y : ℂ} (ht : 0 ≤ t) (hs : |s| ≤ 1) (hq : 0 ≤ q) (hm : ‖u‖ ≤ M) :
    -2*q*(t*s*‖u‖^2+t^2*dot u y) ≤ 2*(t^2*‖u‖^2)+q^2*(M^2+t^2*‖y‖^2) := by
  have hh := (neg_le_abs s).trans hs
  have hu := (neg_le_abs (dot u y)).trans (abs_real_inner_le_norm u y)
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*q*t*‖u‖^2 by positivity),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*q*t^2 by positivity),
    sq_nonneg (t*‖u‖-q*‖u‖),sq_nonneg (t*‖u‖-q*t*‖y‖),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm 2) (sq_nonneg q)]

lemma trace_point (hx : x ∈ Icc (-r) r) (hm : ‖u x‖ ≤ M) (hq : 0 ≤ q) (δ : ℝ) :
    outward δ r q u x ≤ 2*density δ r u x+q^2*(M^2+density δ r (grad δ u) x) :=
  trace_one (cutoff_range hx δ).1 ((slope_bound ..).trans (decay_le ..)) hq hm

end LocalPDE
end DelayedHopf
