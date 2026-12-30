module

public import HopfSolutions.Proof.AmpDerivative

/-! A common scalar majorant for the growth and nonzero-mode inequalities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Amplify

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}

variable {E e : ℝ}

def sizeCost (K : ℝ) := 2*K^2+18
def growthCost (K : ℝ) := 4*K + 18*K*sizeCost K + 18*K^3 + 18*K^2

lemma size_pos (K : ℝ) : 0 < sizeCost K := by unfold sizeCost; positivity
lemma growth_pos (hk : 0 < K) : 0 < growthCost K := by
  have := size_pos K
  unfold growthCost
  positivity

structure Stage (K e w E ε : ℝ) : Prop where
  pos : 0 < K
  small : e ∈ Icc 0 1
  scale : w ∈ Icc 0 1
  err : E ∈ Icc 0 w
  tail : ε ∈ Icc 0 (e*w)

namespace Stage
variable (h₀ : Stage K e w E ε)
include h₀

lemma sum_sq : (E+ε+(K*e+w))^2 ≤ sizeCost K*(e+w^2) := by
  obtain ⟨hk,⟨he,he'⟩,⟨hw,_⟩,⟨hE,hE'⟩,⟨ht,ht'⟩⟩ := h₀
  have hh := ht'.trans (mul_le_of_le_one_left hw he')
  have hu : E+ε+(K*e+w) ≤ K*e+3*w := by linarith
  apply (pow_le_pow_left₀ (by positivity) hu 2).trans
  have hv := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right he he') (sq_nonneg K)
  unfold sizeCost
  linarith only [hv,sq_nonneg (K*e-3*w),sq_nonneg (K*w),he]

lemma hrate (hc : c ≤ K*e) (hm : 0 ≤ M) (hm' : M ≤ K) (hB : B ∈ Icc 0 (K*e)) :
    2*c+6*M*(E+ε+(B+w))^2 ≤ growthCost K*(e+w^2) := by
  have hk := h₀.pos
  have he := h₀.small.1
  have hh := h₀.scale.1
  have h₁ := h₀.err.1
  have h₂ := h₀.tail.1
  have h₃ := hB.1
  have hu : (E+ε+(B+w))^2 ≤ sizeCost K*(e+w^2) :=
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (add_le_add hB.2 le_rfl)) 2).trans h₀.sum_sq
  have hv := mul_le_mul hm' hu (sq_nonneg _) hk.le
  have hw := size_pos K
  have hc' : 2*K+6*K*sizeCost K ≤ growthCost K := by
    unfold growthCost
    linarith only [show 0 ≤ K*sizeCost K by positivity,show 0 ≤ K^3 by positivity,sq_nonneg K,hk]
  linarith only [hc,hv,mul_le_mul_of_nonneg_right hc' (show 0 ≤ e+w^2 by positivity),
    show 0 ≤ K*w^2 by positivity]

end Stage

end Amplify
end DelayedHopf
