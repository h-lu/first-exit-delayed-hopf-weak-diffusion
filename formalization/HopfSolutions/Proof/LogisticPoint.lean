module

public import HopfSolutions.Proof.LogisticPersist

/-! Patching the two logarithmic comparisons to the long-time persistence interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Logistic

variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p P ρ s t y z x r l M D w : ℝ}
variable {X : Space} {u : Trajectory} {e : Extraction} {d : ℕ} {V : Variations}

variable {h₁ : ℝ} {C : Covers}

def Early (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (X : Space)
    (s δ M : ℝ) :=
  let w := profile a b η χ u .mixed (height a b η χ X s) X
  let t := fromVertex a b η χ X s
  t ∈ a.window ∧ |‖u t X‖^2 - w| ≤ δ*weight (plateau a η) w + M*η

def LogWindow (a : Data) (b : Setup) (χ₀ v : ℝ) (V : Variations) :=
  ∀ c K D : ℝ, 0 < c → 0 < K → 0 < D →
    ∀ C₅ > (0:ℝ), ∀ δ > (0:ℝ), ∃ M > (0:ℝ), Uniform a χ₀ fun η χ u =>
      ∀ X ∈ sublevel a η b.g₀, Usable a b η χ u V X c K D →
      let t := thresholdTime a b η χ u X v
      (∀ s ∈ Icc 0 t, Early a b η χ u X s δ M) ∧
      ∀ s ∈ Icc t (t + C₅*L η), Accurate a b η χ u X s δ

theorem point (ha : a.Valid) (hl : Lattice a b.g₀) (h₁p : 0 < h₁)
    (h₁b : h₁ < b.g₀/4) (hv : 0 < v) (hs : SignalBounds a b χ₀ d)
    (hW : LogWindow a b χ₀ v V) (hP : Persistence a b χ₀ h₁ v C) :
    PointComparison a b χ₀ h₁ v C V := by
  obtain ⟨R,hR,h⟩ := persist ha hl h₁p h₁b hv hP
  intro c K D hc hK hD
  refine ⟨cap a.p c D v,cap_pos ha.p_pos hD ..,fun C₅ _ δ hd => ?_⟩
  obtain ⟨M,hM,hw⟩ := hW c K D hc hK hD (max R C₅) (lt_max_of_lt_left hR) δ hd
  refine ⟨M,hM,?_⟩
  filter_upwards [hw,h δ hd,threshold ha hs hc K D hv V,eta_small]
    with η h₁' h₂' h₃' he χ hχ u hu X hx hX t
  have ht := h₃' _ hχ _ hu _ hx hX
  have hs' := h₁' _ hχ _ hu _ hx hX
  have hL : 0 ≤ L η := zero_le_one.trans he.2.2.1
  refine ⟨ht.pos,ht.bound,ht.reach,fun s hs => ⟨fun hst => hs'.1 s ⟨hs,hst⟩,fun hts hr => ?_⟩⟩
  by_cases hcut : s-t ≤ max R C₅*L η
  · exact hs'.2 s ⟨hts,by change s ≤ t + _; linarith only [hcut]⟩
  rcases hr with hr|⟨ho,hh⟩
  · exact False.elim (hcut (hr.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hL)))
  exact h₂' _ hχ _ hu _ hx ho _ ht s
    ((mul_le_mul_of_nonneg_right (le_max_left ..) hL).trans (le_of_not_ge hcut)) hh

end Logistic
end DelayedHopf
