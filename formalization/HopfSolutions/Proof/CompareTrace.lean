module

public import HopfSolutions.Proof.CompareBoundary

/-! Pointwise control by weighted energy at an arbitrary tolerance. -/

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

def half (δ r : ℝ) (u : ℝ → ℂ) := ∫ x in (0:ℝ)..r, density δ r u x

lemma half_le (hr : 0 ≤ r) (hu : Continuous u) (δ : ℝ) :
    half δ r u ≤ mass δ r u :=
  intervalIntegral.integral_mono_interval (neg_nonpos.mpr hr) hr le_rfl
    (Eventually.of_forall fun _ => by unfold density; positivity)
    ((density_cont hu δ r).intervalIntegrable ..)

lemma trace (hδ : 0 < δ) (hr : 0 ≤ r) (hu : ContDiff ℝ 2 u)
    (hb : ∀ x ∈ Icc (-r) r, ‖u x‖ ≤ M) (hq : 0 ≤ q) :
    q*δ*density δ r u 0 ≤ 2*mass δ r u+q^2*(r*M^2+half δ r (grad δ u)) := by
  have hi := (density_cont hu.continuous δ r).intervalIntegrable (μ := volume) 0 r
  have hj := (density_cont (grad_cont hu δ) δ r).intervalIntegrable (μ := volume) 0 r
  have hf := (outward_cont hu δ r q).intervalIntegrable (μ := volume) 0 r
  have hs : Icc 0 r ⊆ Icc (-r) r := Icc_subset_Icc_left (neg_nonpos.mpr hr)
  have hh := intervalIntegral.integral_mono_on hr hf
    ((hi.const_mul 2).add ((intervalIntegrable_const.add hj).const_mul (q^2)))
    (fun x hx => trace_point (hs hx) (hb _ (hs hx)) hq δ)
  rw [trace_eq hδ hu,intervalIntegral.integral_add (hi.const_mul _) ((intervalIntegrable_const.add hj).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const hj,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (half_le hr hu.continuous _) zero_le_two) le_rfl)

theorem point (hδ : 0 < δ) (hr : 0 ≤ r) (hw : decay δ r ≤ 1/2) (hu : ContDiff ℝ 2 u)
    (hb : ∀ x ∈ Icc (-r) r, ‖u x‖ ≤ M) (hq : 0 < q)
    (he : mass δ r u ≤ q^2) (hg : half δ r (grad δ u) ≤ H) :
    δ*‖u 0‖^2 ≤ 4*q*(2+r*M^2+H) := by
  have hw₀ : 1/2 ≤ cutoff δ r 0 := by
    rw [cutoff,show decay δ 0 = 1 by simp [decay]]; linarith
  have hh := (trace hδ hr hu hb hq.le).trans (add_le_add (mul_le_mul_of_nonneg_left he zero_le_two)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hg) (sq_nonneg q)))
  apply le_of_mul_le_mul_left _ hq
  unfold density at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hw₀ 2)
    (show 0 ≤ q*δ*‖u 0‖^2 by positivity)]

end LocalPDE
end DelayedHopf
