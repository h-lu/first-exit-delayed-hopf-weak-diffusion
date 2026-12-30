module

public import HopfSolutions.Proof.SpatialExclusion

/-! Integrating constant bounds on measurable subsets of the normalized circle. -/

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

def onSet (S : Set Space) (c : ℝ) := S.indicator (fun _ => c)

lemma onSet_mem (hx : X ∈ S) (c) : onSet S c X = c := indicator_of_mem hx _

lemma onSet_out (hx : X ∉ S) (c) : onSet S c X = 0 := indicator_of_notMem hx _

lemma onSet_nn (S : Set Space) (hc : 0 ≤ c) (X) : 0 ≤ onSet S c X := by
  by_cases hx : X ∈ S
  · rwa [onSet_mem hx]
  rw [onSet_out hx]

lemma onSet_int (hs : MeasurableSet S) (c) : Integrable (onSet S c) dx :=
  (integrable_const _).indicator hs

lemma onSet_val (hs : MeasurableSet S) (c) : (∫ X, onSet S c X ∂dx) = c*dx.real S := by
  rw [onSet,integral_indicator_const c hs,smul_eq_mul,mul_comm]

lemma energy_int (u : Trajectory) (s) : Integrable (fun X => ‖u s X‖^2) dx :=
  space_integrable ((u s).continuous.norm.pow 2)

lemma integral_upper (hi : Integrable f dx) (hs : MeasurableSet S)
    (hf : ∀ X, f X ≤ p+ε) (hg : ∀ X ∉ S, f X ≤ ε) :
    (∫ X, f X ∂dx) ≤ p*dx.real S + ε := by
  have hh (X) : f X ≤ onSet S p X+ε := by
    by_cases hx : X ∈ S
    · rw [onSet_mem hx]; exact hf X
    rw [onSet_out hx,zero_add]; exact hg X hx
  have ht := integral_mono hi ((onSet_int hs p).add (integrable_const ε)) hh
  rw [integral_add' (onSet_int hs p) (integrable_const ε),onSet_val hs] at ht
  simpa using ht

lemma integral_lower {U : Set Space} (hi : Integrable f dx) (hs : MeasurableSet S)
    (hu : MeasurableSet U) (hp : 0 ≤ p) (he : 0 ≤ ε) (hf : ∀ X, 0 ≤ f X)
    (hg : ∀ X ∈ S, X ∉ U → p ≤ f X+ε) :
    p*dx.real S-(ε+p*dx.real U) ≤ ∫ X, f X ∂dx := by
  have hh (X) : onSet S p X ≤ f X+ε+onSet U p X := by
    have h₀ := add_nonneg (hf X) he
    by_cases hx : X ∈ S
    · rw [onSet_mem hx]
      by_cases hy : X ∈ U
      · rw [onSet_mem hy]; exact le_add_of_nonneg_left h₀
      exact (hg X hx hy).trans (le_add_of_nonneg_right (onSet_nn U hp X))
    rw [onSet_out hx]
    exact add_nonneg h₀ (onSet_nn U hp X)
  have ht := integral_mono (onSet_int hs p)
    ((hi.add (integrable_const ε)).add (onSet_int hu p)) hh
  rw [onSet_val hs,integral_add' (hi.add (integrable_const ε)) (onSet_int hu p),
    integral_add' hi (integrable_const ε),onSet_val hu] at ht
  rw [sub_le_iff_le_add,← add_assoc]
  simpa using ht

end Spatial
end DelayedHopf
