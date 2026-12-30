module

public import HopfSolutions.Proof.CompareAbsorb

/-! Integrated local energy estimate with a common bound for the two error terms. -/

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

def mass (δ r : ℝ) (u : ℝ → ℂ) := ∫ x in -r..r, density δ r u x
def work (δ r : ℝ) (u v : ℝ → ℂ) := ∫ x in -r..r, motion δ r u v x

lemma density_cont (hu : Continuous u) (δ r : ℝ) : Continuous (density δ r u) :=
  ((cutoff_cont δ r).pow 2).mul (hu.norm.pow 2)

lemma motion_cont (hu : Continuous u) (hv : Continuous v) (δ r : ℝ) :
    Continuous (motion δ r u v) :=
  ((cutoff_cont δ r).pow 2).mul (hu.inner hv)

lemma mass_nn (hr : 0 ≤ r) (δ : ℝ) (u : ℝ → ℂ) : 0 ≤ mass δ r u :=
  intervalIntegral.integral_nonneg (neg_le_self hr) (fun _ _ => by unfold density; positivity)

lemma density_bound (hx : x ∈ Icc (-r) r) (hu : ‖u x‖ ≤ M) (δ : ℝ) :
    density δ r u x ≤ M^2 := by
  have h := cutoff_range hx δ
  exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h.1 (h.2.trans (decay_le ..)))).trans
    (pow_le_pow_left₀ (norm_nonneg _) hu _)

lemma mass_le (hr : 0 ≤ r) (hu : Continuous u) (hb : ∀ x ∈ Icc (-r) r, ‖u x‖ ≤ M) (δ : ℝ) :
    mass δ r u ≤ 2*r*M^2 := by
  have hh := intervalIntegral.integral_mono_on (μ := volume) (neg_le_self hr)
    ((density_cont hu δ r).intervalIntegrable _ _) intervalIntegrable_const
    (fun x hx => density_bound hx (hb x hx) δ)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hh
  exact hh.trans_eq (by ring)

lemma rate (ha : a.Valid) (hδ : 0 < δ) (hr : 0 ≤ r) (hc : 0 ≤ C)
    (he : decay δ r ≤ ε) (hu : ContDiff ℝ 2 u) (hv : Continuous v)
    (hm : ∀ x ∈ Icc (-r) r, ‖u x‖ ≤ M)
    (hb : ∀ x ∈ Icc (-r) r, ‖δ^2 • v x - diffusion a * lap δ u x‖ ≤ C*‖u x‖ + ε) :
    δ^2 * work δ r u v ≤ loss a C M * (mass δ r u+2*r*ε^2) := by
  have hd := (density_cont hu.continuous δ r).intervalIntegrable (μ := volume) (-r) r
  have hw := (motion_cont hu.continuous hv δ r).intervalIntegrable (μ := volume) (-r) r
  have hf := (flux_cont hu a δ r).intervalIntegrable (μ := volume) (-r) r
  have hh := intervalIntegral.integral_mono_on (neg_le_self hr)
    ((hw.const_mul (δ^2)).sub hf)
    ((hd.add intervalIntegrable_const).const_mul (loss a C M))
    (fun x hx => pointwise ha hx hc he (hm x hx) (hb x hx))
  rw [intervalIntegral.integral_sub (hw.const_mul _) hf,flux_zero hδ hu,sub_zero,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hd intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,show r- -r=2*r by ring] at hh
  exact hh

end LocalPDE
end DelayedHopf
