module

public import HopfSolutions.Proof.ExitJoint

/-! Simultaneous control of the thresholds on a real interval around a retained point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Persist

open Logistic
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {d m n : ℕ} {V : Variations} {J : Covers}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {U : ℝ → Jet} {S : Finset ℤ} {ζ ξ : ℂ} {f g : ℂ → ℂ}

structure Neighbors (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (x : ℝ)
    (V : Variations) (v B C M : ℝ) : Prop where
  control : ∀ y : ℝ, |y-x| ≤ η/2 →
    (y:Space) ∈ sublevel a η b.g₀ ∧ |gap a η y-gap a η x| ≤ B*η ∧
    Timing a.p η (seed a b η χ u y) v (thresholdTime a b η χ u y v) C ∧
    V η χ u y ≤ M*η^(1/4:ℝ)*‖(signal a b η χ u y).1‖

lemma neighbors (q : Exit.Base a b χ₀ v d J V) :
    ∃ B C M : ℝ, 0 < B ∧ 0 < C ∧ 0 < M ∧ Uniform a χ₀ fun η χ u =>
      ∀ x : ℝ, (x:Space) ∈ sublevel a η (b.g₀/2) → (x:Space) ∉ omitted η (J η χ u) →
        Neighbors a b η χ u x V v B C M := by
  have hg := q.clock.1
  obtain ⟨B,hB,hst⟩ := Spatial.steps q.clock zero_lt_one
  obtain ⟨c,M,hc,hM,hs⟩ := q.scales.2
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr q.order
  refine ⟨B,cap a.p c (d:ℝ) v,M,hB,cap_pos q.valid.p_pos hd ..,hM,?_⟩
  filter_upwards [eta_small,hst,Spatial.scale B (half_pos hg),hs,
    threshold q.valid q.signal hc M (d:ℝ) q.threshold.1 V]
    with η he h₁ h₂ h₃ h₄ χ hχ u hu x hx hn
  constructor
  intro y hy
  have hx' := Clock.sublevel_mono _ _ (half_le_self hg.le) hx
  obtain ⟨hy',hgap⟩ := h₁.near hg h₂.le hx (hy.trans (by rw [one_mul]; exact half_le_self he.1.le))
  obtain ⟨hl,hv,_⟩ := h₃ _ hχ _ hu x hx' hn y hy
    (Clock.sublevel_mono _ _ (by linarith : b.g₀ ≤ 3*b.g₀/2) hy')
  refine ⟨hy',hgap,h₄ _ hχ _ hu _ hy' ⟨?_,hv.trans ?_⟩,hv⟩
  · rw [← Real.rpow_natCast] at hl; exact hl
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge he.1 he.2.1 (by norm_num)) hM.le) (norm_nonneg _)

end Persist
end DelayedHopf
