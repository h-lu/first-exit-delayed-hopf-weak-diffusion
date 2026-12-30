module

public import HopfSolutions.Proof.PersistSynchronize

/-! Reduction to a late trace on every logarithmic patch around a retained center. -/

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

def Late (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (Y : Space)
    (V : Variations) (K M v s : ℝ) :=
  ∃ x T : ℝ, (fromVertex a b η χ Y) T = s ∧ (20/a.p)*L η ≤ T-x ∧
    Saturate.Linked a b η χ u Y V K M v (1/4) x T 20

theorem together (q : Exit.Base a b χ₀ v d J V) (w₀ : Saturate.Supply a b χ₀ V K D H) :
    ∃ C₅ M : ℝ, 0 < C₅ ∧ 0 < M ∧ Uniform a χ₀ fun η χ u =>
      ∀ x : ℝ, (x:Space) ∈ sublevel a η (b.g₀/2) → (x:Space) ∉ omitted η (J η χ u) →
        ∀ y : ℝ, |y-x| ≤ η/2 → Late a b η χ u y V K M v (start a b η χ u x v C₅) := by
  obtain ⟨B,C,M,hB,hC,hM,hn⟩ := neighbors q
  have hp := q.valid.p_pos
  let R := 20/a.p
  have hr : 0 < R := by unfold R; positivity
  have hh : (1/4:ℝ) ∈ Ioc (0:ℝ) (1/4) := ⟨by norm_num,le_rfl⟩
  have hv := (Saturate.level q.valid q.threshold.1 q.threshold.2).1
  refine ⟨R+B+C,M,by positivity,hM,?_⟩
  filter_upwards [eta_small,hn,w₀.linked q.signal hM.le hh hv (R+2*B+2*C) 20]
    with η he h₁ h₂ χ hc u hu x hx ho y hy
  have hg := h₁ _ hc _ hu x hx ho
  obtain ⟨ht,_,hm,hw⟩ := hg.control y hy
  obtain ⟨T,hT,hl,hr'⟩ := hg.synchronized q.valid he.1 he.2.2.1 hB hy R
  have hn' := sub_nonneg.mp ((mul_nonneg hr.le (zero_le_one.trans he.2.2.1)).trans hl)
  exact ⟨_,T,hT,hl,h₂ _ hc _ hu _ ht hw _ T hm.pos.le hn' hr' hm.reach⟩

end Persist
end DelayedHopf
