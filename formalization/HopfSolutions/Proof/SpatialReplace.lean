module

public import HopfSolutions.Proof.SpatialSlope

/-! The forced replacement, with the same waves in both differentiated masses. -/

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

lemma speed_dist (ha : a.Valid) (he : η ∈ Ioc 0 1) (ht : η*(2*a.M) ≤ (plateau a η)/2)
    (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F) (hr : Readable a b η χ u)
    (hg : ∀ X, |(profile a b η χ u Extraction.forced) h X-(profile a b η χ u Extraction.mixed) h X| ≤ ε*(sensitivity a b η χ u) h X) (hc : price a*ε ≤ δ) :
    |speed a b η χ u .mixed F h - speed a b η χ u .forced F h| ≤
      δ*(∫ X, (sensitivity a b η χ u) h X ∂dx)/η := by
  have h₁ := (hr.diff ha he.1 ht hb hf .mixed h).1
  have h₂ := (hr.diff ha he.1 ht hb hf .forced h).1
  have hp := ha.plateau_pos he.1
  have hd : Integrable ((sensitivity a b η χ u) h) dx := hr.integrable_response hp .mixed h
  rw [speed,speed,← integral_sub h₁ h₂,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hd.const_mul (δ/η)) ?_).trans_eq ?_
  swap
  · rw [integral_const_mul]; ring
  apply Eventually.of_forall
  intro X
  rw [Real.norm_eq_abs]
  apply (differential_dist ha he ht hb hf b u h X).trans
  apply (mul_le_mul_of_nonneg_left (hg X) (div_pos (price_pos ha) he.1).le).trans
  rw [← mul_assoc,div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc he.1.le)
    (Logistic.sensitivity_mem hp b χ u h X).1

theorem replacement (ha : a.Valid) (hn : a.p ∉ exceptional)
    (hs : SignalBounds a b χ₀ d) (hp : Prepared a b χ₀)
    (hr : Uniform a χ₀ (Readable a b)) (h₁) : Replacement a b χ₀ h₁ := by
  obtain ⟨K,hK,hg⟩ := Peak.logarithms ha hn hs
  refine ⟨K,hK,fun δ hd => ?_⟩
  have hl := Logistic.scale_mul (by norm_num : (0:ℝ) < 1/3) K
  have he : Tendsto (fun η : ℝ => 12*(K*η^(1/3:ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using hl.const_mul 12
  have hx : Tendsto (fun η : ℝ => price a*(12*(K*η^(1/3:ℝ)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using he.const_mul (price a)
  filter_upwards [eta_small,hg δ hd,hr,hp.2 b.ball le_rfl,thin ha,
    hl.eventually_le_const (by norm_num : (0:ℝ)<1/2),he.eventually_le_const hd,
    hx.eventually_le_const hd] with η hη h h₀ h₂ ht h₃ h₄ h₅ χ hχ u hu
  obtain ⟨hv,hm,_⟩ := h _ hχ _ hu
  have hb := (h₂ _ hχ _ hu).2.1
  have hR := h₀ _ hχ _ hu
  have hP := ha.plateau_pos hη.1
  refine ⟨hv,hm,fun t _ => ⟨fun X => ?_,fun F hf => ?_⟩⟩
  · exact (replace_profile hP hv h₃ t X).trans
      (mul_le_mul_of_nonneg_right h₄ (Logistic.sensitivity_mem hP b χ u t X).1)
  exact ⟨_,_,(hR.diff ha hη.1 ht hb hf .mixed t).2,(hR.diff ha hη.1 ht hb hf .forced t).2,
    speed_dist ha ⟨hη.1,hη.2.1⟩ ht hb hf hR (replace_profile hP hv h₃ t) h₅⟩

end Spatial
end DelayedHopf
