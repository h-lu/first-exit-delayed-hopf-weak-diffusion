module

public import HopfSolutions.Proof.SpatialPost

/-! A pointwise majorant with separate costs for the strip and the deleted set. -/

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

def majorant (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory)
    (J : Covers) (h C ε K M D : ℝ) (X : Space) :=
  ε*(sensitivity a b η χ u) h X + (ε*η+K*η^2) + onSet (Clock.strip a η h (cut C η)) (M*η) X + onSet (omitted η (J η χ u)) D X

def priceAll (a : Data) (k H K : ℝ) := pastCost a k+H+deepCost a K
def lossAll (a : Data) (B : ℝ) := B^2+2+6*a.M

lemma prices (ha : a.Valid) (hk : 0 < k) (hH : 0 < H) (hK : 0 < K) :
    0 < priceAll a k H K ∧ pastCost a k+H ≤ priceAll a k H K ∧
    deepCost a K ≤ priceAll a k H K := by
  have hm := ha.M_pos
  have hp := ha.p_pos
  have h₀ : 0 < pastCost a k := by unfold pastCost; positivity
  have h₂ : 0 < deepCost a K := by unfold deepCost; positivity
  rw [priceAll]
  exact ⟨by positivity,le_add_of_nonneg_right h₂.le,le_add_of_nonneg_left (by positivity)⟩

lemma combine (ha : a.Valid) (hv : b.Valid a h₁) (he : η ∈ Ioc 0 1) (hl : 1 ≤ L η)
    (hp : (plateau a η) ≤ 2) (ht : η*(2*a.M) ≤ (plateau a η)/2) (hk : 0 < k) (hH : 0 < H)
    (hc : 0 < C) (hK : 0 < K) (hε : 0 < ε) (hM : 0 < M)
    (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F) (hh : h ≤ h₁)
    (hs : (stamp a η χ) h ∈ Icc (entry a b η) (finish a b η))
    (hw : Before a b η χ u k) (hu : ‖u ((stamp a η χ) h)‖ ≤ B)
    (hw' : ∀ X ∈ (sublevel a η b.g₀), (stamp a η χ) h ≤ (fromVertex a b η χ X) 0 → (profile a b η χ u Extraction.mixed) h X ≤ H*η^(16/3:ℝ))
    (hr : Regions a b η χ u J h₁ C K ε M) (X) :
    |(discrepancy a b η χ u F h) X| ≤ majorant a b η χ u J h C ε (priceAll a k H K) (M+6*a.M) (lossAll a B) X := by
  have hm := ha.M_pos
  have hη := he.1
  have hz := zero_lt_one.trans_le hl
  obtain ⟨h₀,h₂,h₃⟩ := prices ha hk hH hK
  have h₄ : 0 < lossAll a B := by unfold lossAll; positivity
  have h₅ := onSet_nn (Clock.strip a η h (cut C η)) (show 0 ≤ (M+6*a.M)*η by positivity) X
  have h₆ := mul_nonneg hε.le (Logistic.sensitivity_mem (ha.plateau_pos he.1) b χ u h X).1
  rw [majorant]
  by_cases hn : X ∈ (omitted η (J η χ u))
  · rw [onSet_mem hn]
    exact (discrepancy_deleted ha he hp hb hf hu X).trans (le_add_of_nonneg_left (by positivity))
  apply le_add_of_le_of_nonneg _ (onSet_nn _ h₄.le X)
  by_cases hx : (Peak.Past a b η χ X) ((stamp a η χ) h)
  · apply le_add_of_le_of_nonneg _ h₅
    apply (discrepancy_before ha hv he hl ht hk hH hb hf hh hs hw hx hw').trans
    exact le_add_of_nonneg_of_le h₆ (le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)))
  by_cases hy : X ∈ (sublevel a η (h-cut C η))
  · obtain ⟨_,hw₁,hw₂⟩ := hr.inside _ hh _ hy hn
    have h₇ : 0 < cut C η := by unfold cut; positivity
    have h₈ := Clock.sublevel_mono _ _ (sub_le_self h h₇.le) hy
    apply le_add_of_le_of_nonneg _ h₅
    exact (discrepancy_deep ha he hK hb hf h₈ hw₁ hw₂).trans
      (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))))
  have hu' : X ∈ (sublevel a η (h+cut C η)) := Classical.byContradiction (fun h₉ => hx (hr.before h X h₉))
  rw [onSet_mem (strip_of hu' hy)]
  exact (discrepancy_strip ha he.1 hb hf (hr.after _ hh X hx hn)).trans
    (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)

end Spatial
end DelayedHopf
