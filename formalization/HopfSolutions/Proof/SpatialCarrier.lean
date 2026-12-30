module

public import HopfSolutions.Proof.SpatialLower
public import HopfSolutions.Proof.PairBounds

/-! A uniform Lipschitz estimate for the carrier flow at bounded real times. -/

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

open Carrier Metric
open scoped NNReal

lemma flow_lip (χ₀ B : ℝ) :
    ∃ K : ℝ≥0, ∀ χ : ℝ, |χ| ≤ χ₀ → LipschitzOnWith K (rhs χ) (closedBall 0 B) := by
  obtain ⟨K,hK⟩ := Flow.lip_ball (smooth 0) B
  refine ⟨⟨(1+|χ₀|)*K,by positivity⟩,fun χ hc => LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hs (u : State) : rhs χ u = beta χ • rhs 0 u := by
    ext1 i
    simp [rhs,beta,mul_assoc]
    ring
  have ht := hK.dist_le_mul x hx y hy
  rw [dist_eq_norm] at ht
  rw [dist_eq_norm,hs,hs,← smul_sub,norm_smul]
  exact (mul_le_mul (Field.beta_cap (hc.trans (le_abs_self χ₀))) ht (norm_nonneg _)
    (by positivity)).trans_eq (mul_assoc _ _ _).symm

lemma flow_dist {k : ℝ≥0} {x y : State} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hl : LipschitzOnWith k (rhs χ) (closedBall 0 B)) (ht : 0 ≤ t) :
    ‖solution χ x t-solution χ y t‖ ≤ ‖x-y‖*Real.exp (k*t) := by
  obtain ⟨f,hf⟩ := Flow.segment_exists (smooth χ) (inward χ) x t
  obtain ⟨g,hg⟩ := Flow.segment_exists (smooth χ) (inward χ) y t
  rw [solution,solution,Flow.path_eq _ _ hf ⟨ht,le_rfl⟩,Flow.path_eq _ _ hg ⟨ht,le_rfl⟩]
  have hh := Flow.bounded_dist hl hf.2 hg.2
    (fun _ h => by rw [mem_closedBall,dist_zero_right]; exact (hf.bound (inward χ) h).trans hx)
    (fun _ h => by rw [mem_closedBall,dist_zero_right]; exact (hg.bound (inward χ) h).trans hy) ht
  simpa only [hf.1,hg.1,sub_zero,dist_eq_norm] using hh

lemma initial_bound (ha : a.Valid) :
    ∃ B > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), (∀ X, ‖initial a η X‖ ≤ B) ∧
      ∀ X (y : ℝ), ‖initial a η (X+(y:Space))-initial a η X‖ ≤ B*|y| := by
  obtain ⟨K,hK,h⟩ := Band.A_upper ha 1
  refine ⟨K,hK,?_⟩
  filter_upwards [h,slow_interval ha 1] with η hh ht
  have hh' : Cwave a η = Band.A a η 0 := by
    simp only [Band.A,Cwave,Band.incident_pair,slow_zero,
      show Band.F a η 0 = incidentCoeff a η (s₀ a η) by ext1 i; exact Band.F_zero a η i]
  obtain ⟨h₁',h₂⟩ := hh _ ht
  rw [← hh'] at h₁' h₂
  exact ⟨fun X => (pi_norm_le_iff_of_nonneg hK.le).mpr fun i => h₁' i X,
    fun X y => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => h₂ i X y⟩


lemma wave_lip (ha : a.Valid) (χ₀ T : ℝ) :
    ∃ K > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ → ∀ F,
      CarrierPair a η χ F → ∀ t ≤ T, Band.Spatial (fun i => F i t) K := by
  obtain ⟨B,hB,hb⟩ := initial_bound ha
  obtain ⟨k,hk⟩ := flow_lip χ₀ B
  refine ⟨Real.exp (a.M*T)*(B*Real.exp (k*Carrier.r a T)),by positivity,?_⟩
  filter_upwards [hb] with η h₀ χ hc F hf t ht i X y
  have hm := ha.M_pos
  have hr : Carrier.r a t ≤ Carrier.r a T := div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by positivity))) (by positivity)
  have hz := flow_dist (h₀.1 (X+(y:Space))) (h₀.1 X) (hk _ hc) (r_pos ha t).le
  have hy := (norm_le_pi_norm (solution χ (initial a η (X+(y:Space))) (Carrier.r a t)-
    solution χ (initial a η X) (Carrier.r a t)) i).trans hz
  have hD := hy.trans (mul_le_mul (h₀.2 _ _) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hr k.coe_nonneg)) (Real.exp_pos _).le (by positivity))
  rw [pair_eq ha hf]
  dsimp only [evolve]
  rw [← mul_sub,norm_mul,norm_factor]
  exact (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hm.le)) hD
    (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)

lemma wave_uniform (ha : a.Valid) (hl : ClockExists a) (χ₀ h₁ : ℝ) :
    ∃ K > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ → ∀ F,
      CarrierPair a η χ F → ∀ h ≤ h₁, Band.Spatial (fun i => F i (time a η χ h)) K := by
  obtain ⟨M,_,hh⟩ := hl
  obtain ⟨K,hK,h⟩ := wave_lip ha χ₀ (M+a.Y/a.p+1+h₁)
  refine ⟨K,hK,?_⟩
  filter_upwards [hh,h,eta_small,drift_zero a χ₀ zero_lt_one] with η hm hg he hd χ hc F hf t ht
  apply hg _ hc _ hf
  rw [time,stamp_eq,slow,add_sub_cancel_left,mul_div_cancel_left₀ _ (pow_pos he.1 3).ne']
  linarith only [ht,(abs_le.mp hm.2.2.1).2,(abs_le.mp (hd χ hc)).2]

end Spatial
end DelayedHopf
