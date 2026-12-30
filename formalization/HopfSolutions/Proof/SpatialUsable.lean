module

public import HopfSolutions.Proof.SpatialCut

/-! Availability of the scalar comparison at every nondeleted point. -/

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

lemma representative (X : Space) : ∃ x : ℝ, (x:Space) = X :=
  ⟨(AddCircle.equivIco (2*π) 0 X).val,AddCircle.coe_equivIco⟩

lemma usable (hg : 0 < b.g₀) (hs : TwoScales a b χ₀ d J V) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ Uniform a χ₀ fun η χ u =>
      ∀ X ∈ (sublevel a η b.g₀), X ∉ (omitted η (J η χ u)) → Usable a b η χ u V X c K (d:ℝ) := by
  obtain ⟨c,K,hc,hK,hs⟩ := hs.2
  refine ⟨c,K,hc,hK,?_⟩
  filter_upwards [eta_small,hs] with η he h χ hχ u hu X hx hn
  obtain ⟨x,rfl⟩ := representative X
  obtain ⟨h₁,h₂,_⟩ := h _ hχ _ hu x hx hn x (by simpa using (half_pos he.1).le)
    (Clock.sublevel_mono _ _ (by linarith : b.g₀ ≤ 3*b.g₀/2) hx)
  refine ⟨by rw [← Real.rpow_natCast] at h₁; exact h₁,h₂.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge he.1 he.2.1 (by norm_num)) hK.le) (norm_nonneg _)

structure Timed (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (X : Space)
    (v h₁ B ε M : ℝ) : Prop where
  timing : Logistic.Timing a.p η (Logistic.seed a b η χ u X) v (thresholdTime a b η χ u X v) B
  early : ∀ h, 0 ≤ (Transfer.elapsed a b η χ h X) → (Transfer.elapsed a b η χ h X) ≤ (thresholdTime a b η χ u X v) →
    |‖u ((stamp a η χ) h) X‖^2-(profile a b η χ u Extraction.mixed) h X| ≤ ε*(sensitivity a b η χ u) h X+M*η
  late : ∀ h ≤ h₁, (thresholdTime a b η χ u X v) ≤ (Transfer.elapsed a b η χ h X) →
    |‖u ((stamp a η χ) h) X‖^2-(profile a b η χ u Extraction.mixed) h X| ≤ ε*((sensitivity a b η χ u) h X+η)

theorem timed (hb : b.Valid a h₁) (hd : 0 < d) (hvp : 0 < v)
    (hs : TwoScales a b χ₀ d J V) (hp : PointComparison a b χ₀ h₁ v J V) :
    ∃ B > (0:ℝ), ∀ ε > (0:ℝ), ∃ M > (0:ℝ), Uniform a χ₀ fun η χ u =>
      ∀ X ∈ (sublevel a η b.g₀), X ∉ (omitted η (J η χ u)) → Timed a b η χ u X v h₁ B ε M := by
  obtain ⟨c,K,hc,hK,h⟩ := usable hb.2.1 hs
  obtain ⟨B,hB,hp⟩ := hp _ _ (d:ℝ) hc hK (by positivity)
  refine ⟨B,hB,fun ε he => ?_⟩
  obtain ⟨M,hM,hh⟩ := hp 1 zero_lt_one ε he
  refine ⟨M,hM,?_⟩
  filter_upwards [eta_small,h,hh] with η hη h₀ h₂ χ hχ u hu X hx hn
  obtain ⟨ht,hb',hr,hg⟩ := h₂ _ hχ _ hu _ hx (h₀ _ hχ _ hu _ hx hn)
  have hv : 0 < Logistic.seed a b η χ u X := by
    have ht' : 0 < Logistic.seed a b η χ u X * Real.exp (a.p*thresholdTime a b η χ u X v) :=
      hvp.trans_eq hr.symm
    exact pos_of_mul_pos_left ht' (Real.exp_pos _).le
  refine ⟨⟨hv,ht,hb',hr⟩,fun t ht₁ ht₂ => ?_,fun t ht₁ ht₂ => ?_⟩
  · have hh' := ((hg _ ht₁).1 ht₂).2
    change |‖u (fromVertex _ _ _ _ _ _) X‖^2-profile a b η χ u .mixed (Logistic.height _ _ _ _ _ _) X| ≤
      ε*sensitivity a b η χ u (Logistic.height _ _ _ _ _ _) X+M*η at hh'
    rw [Logistic.height_elapsed hη.1,Logistic.at_elapsed hη.1] at hh'
    exact hh'
  have hh' := ((hg _ (ht.le.trans ht₂)).2 ht₂
    (Or.inr ⟨hn,(Logistic.height_elapsed hη.1 ..).le.trans ht₁⟩)).2
  change |‖u (fromVertex _ _ _ _ _ _) X‖^2-profile a b η χ u .mixed (Logistic.height _ _ _ _ _ _) X| ≤
    ε*(sensitivity a b η χ u (Logistic.height _ _ _ _ _ _) X+η) at hh'
  rw [Logistic.height_elapsed hη.1,Logistic.at_elapsed hη.1] at hh'
  exact hh'

end Spatial
end DelayedHopf
