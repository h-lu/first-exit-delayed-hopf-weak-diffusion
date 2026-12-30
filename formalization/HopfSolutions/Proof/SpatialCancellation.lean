module

public import HopfSolutions.Proof.SpatialMask

/-! Uniform cancellation on the complement of the moving sublevel by Haar translation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spatial

open Peak
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {j n : ℤ} {d m : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : Space → ℝ} {S : Set Space}

lemma cancel (hi : Integrable f dx) (hm : MeasurableSet S)
    (hf : ∀ X, |f X+f (X+Y)| ≤ onSet S B X+D) :
    2*|∫ X, f X ∂dx| ≤ B*dx.real S+D := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  have ht := hi.comp_add_right Y
  have hg := (onSet_int hm B).add (integrable_const (μ := dx) D)
  have h₀ := norm_integral_le_of_norm_le (f := fun X => f X+f (X+Y)) hg
    (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hf X)
  rw [integral_add hi ht,integral_add_right_eq_self,← two_mul,Real.norm_eq_abs,
    abs_mul,abs_of_pos zero_lt_two,integral_add' (onSet_int hm B) (integrable_const D),
    onSet_val hm] at h₀
  simpa using h₀

def Cross (a : Data) (χ₀ h₁ : ℝ) :=
  ∀ δ > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ →
    ∀ F, CarrierPair a η χ F → ∀ h ∈ Icc 0 h₁,
      |∫ X, exterior a η h (cross a η χ F h) X ∂dx| ≤ δ

theorem cancellation (ha : a.Valid) (hb : b.Valid a h₁) (hl : Lattice a b.g₀)
    (χ₀ : ℝ) : Cross a χ₀ h₁ := by
  obtain ⟨K,hK,hk⟩ := wave_uniform ha hl.2.1 χ₀ h₁
  obtain ⟨B,_,hB⟩ := steps hl zero_lt_one
  have hm := ha.M_pos
  intro δ hd
  obtain ⟨r,hr,hh⟩ := Clock.thin_uniform hl (div_pos hd
    (show 0 < 2*(4*a.M) by positivity))
  filter_upwards [turn_small ha,hk,hB,hh,scale B hr,scale (4*√a.M*K) hd] with
    η h₀ h₂ h₃ h₄ h₅ h₆ χ hc F hf h ht
  have hP := Carrier.boundedPair ha η χ
  have hv := (h₂ _ hc _ hf h ht.2)
  have h₇ := cross_shift hP hf hv h₀.1
  have h₈ := ht.2.trans (show h₁ ≤ b.g₀ by linarith [hb.2.1,hb.2.2.1])
  have ht' : h ∈ Icc 0 (2*b.g₀) := ⟨ht.1,by linarith [hb.2.1]⟩
  have hu := measureReal_mono (μ := dx)
    (show Clock.strip a η h (B*η) ⊆ Clock.strip a η h r from fun _ hx => ⟨hx.1,hx.2.trans h₅.le⟩)
  have hw := (lt_div_iff₀' (by positivity : 0 < 2*(4*a.M))).mp (hu.trans_lt (h₄ _ ht'))
  have hy := mask_pair (by positivity : 0 ≤ 4*√a.M*K*|(turn a η)|) (cross_le ha hP hf h) h₇
    (fun _ hx => same_side h₃ h₈ h₀.2 hx)
  have hz := cancel (exterior_int ha (space_integrable (cross_cont hf h)) h)
    (Geometry.strip_meas ha η h (B*η)) hy
  linarith only [hz,hw,h₆,mul_le_mul_of_nonneg_left h₀.2 (by positivity : 0 ≤ 4*√a.M*K)]

end Spatial
end DelayedHopf
