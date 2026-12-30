module

public import HopfSolutions.Proof.Dissipative
public import HopfSolutions.Proof.GrowthWeights

/-! Continuation for a prescribed finite time under an a priori bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

lemma continue_until {F : E → E} (hf : ContDiff ℝ 1 F) {x₀ : E}
    (ht : 0 ≤ T) (hx : ‖x₀‖ ≤ B)
    (hb : ∀ t ∈ Icc 0 T, ∀ q, Flow.Segment F x₀ t q → ‖q t‖ ≤ B) :
    ∃ q, Flow.Segment F x₀ T q := by
  obtain ⟨δ,hd,h⟩ := Flow.step hf B ((norm_nonneg _).trans hx)
  have h' (n : ℕ) : ∃ q, Flow.Segment F x₀ (min T (n*δ)) q := by
    induction n with
    | zero =>
      obtain ⟨q,hq⟩ := h x₀ hx
      exact ⟨q,hq.restrict ((min_le_right ..).trans (by simp [hd.le]))⟩
    | succ n ih =>
      obtain ⟨q,hq⟩ := ih
      have he : 0 ≤ min T (n*δ) := le_min ht (by positivity)
      obtain ⟨v,hv⟩ := h _ (hb _ ⟨he,min_le_left ..⟩ _ hq)
      obtain ⟨g,hg⟩ := hq.extend he hd.le hv
      refine ⟨g,hg.restrict ?_⟩
      rw [Nat.cast_succ,add_mul,one_mul,← min_add_add_right]
      exact min_le_min (by linarith) le_rfl
  obtain ⟨n,hn⟩ := exists_nat_gt (T/δ)
  simpa only [min_eq_left ((div_lt_iff₀ hd).mp hn).le] using h' n

end Band
end DelayedHopf
