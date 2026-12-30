module

public import HopfSolutions.Proof.SpinEnvelope

/-! Integration of the full and oscillatory inequalities, with a decaying and a constant source. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spin

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

variable {f₀ : ℝ → ℝ}

namespace Span
variable (h : Span p k e x T)
include h

lemma compare (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) (hc : 0 ≤ c)
    (hf : ContinuousOn f₀ (Icc x T)) (hx : f₀ x ≤ A)
    (hs : ∀ t ∈ Icc x T, Support f₀ (Icc x T) t
      ((-c+scale p k e (t-x))*f₀ t + supply c B D x t)) :
    f₀ T ≤ ((A+B*(T-x))*Real.exp (-c*(T-x)) + D)*Amplify.charge p k := by
  have hh : f₀ T ≤ fence p k e c A B D x T := by
    apply Amplify.comparison h.start hf (g₁ := fence p k e c A B D x)
      (α := fun t => -c+scale p k e (t-x)) (β := supply c B D x)
      _ (fun t ht => add_le_add (le_refl (-c)) (h.scale_le ht)) hs
      (fun t _ => fence_deriv h.pos k e c A B D x t)
    · intro t ht
      exact add_le_add le_rfl (le_mul_of_one_le_right
        (by unfold supply; positivity) (h.bound ht).1)
    rw [fence_start]
    exact hx.trans (le_add_of_nonneg_right hd)
  have := sub_nonneg.mpr h.start
  exact hh.trans (mul_le_mul_of_nonneg_left (h.bound ⟨h.start,le_rfl⟩).2 (by positivity))

lemma bootstrap (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ContinuousOn f₀ (Icc x T)) (hx : f₀ x ≤ A)
    (hs : ∀ t ∈ Icc x T, f₀ t ≤ R → Support f₀ (Icc x T) t
      (scale p k e (t-x)*f₀ t + B))
    (hu : (A+B*(T-x))*Amplify.charge p k < R) :
    ∀ t ∈ Icc x T, f₀ t ≤ (A+B*(T-x))*Amplify.charge p k := by
  have hv (t) (ht : t ∈ Icc x T) :
      fence p k e 0 A B 0 x t ≤ (A+B*(T-x))*Amplify.charge p k := by
    have := sub_nonneg.mpr ht.1
    simp only [fence,neg_zero,zero_mul,Real.exp_zero,mul_one,add_zero]
    exact mul_le_mul (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 (le_refl x)) hb)) (h.bound ht).2
      (Real.exp_pos _).le (add_nonneg ha (mul_nonneg hb (sub_nonneg.mpr h.start)))
  have hh := Amplify.bootstrap h.start hf (continuousOn_const (c := R))
    (g₁ := fence p k e 0 A B 0 x) (show f₀ x ≤ _ by simpa only [fence_start,add_zero] using hx)
    (fun t ht => h.scale_le ht) (β := fun _ => B) hs
    (fun t _ => fence_deriv h.pos k e 0 A B 0 x t)
    (fun t ht => by
      simp only [neg_zero,zero_add,supply,zero_mul,Real.exp_zero,mul_one,add_zero]
      exact add_le_add le_rfl (le_mul_of_one_le_right hb (h.bound ht).1))
    (fun t ht => (hv t ht).trans_lt hu)
  exact fun t ht => (hh t ht).trans (hv t ht)

end Span

end Spin
end DelayedHopf
