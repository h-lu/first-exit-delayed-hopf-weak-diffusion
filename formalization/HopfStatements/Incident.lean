module

public import HopfStatements.Core

/-! In the incident and propagation statements the compactness of the physical circle
is first needed by the flow bound. Reuse the fixed-data witness for 2. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

attribute [local instance] Data.Valid._proof_1

/-- Uniform solvability and boundedness of the dissipative solution through p+1. -/
def NonlinearFlow (a : Data) (χ₀ : ℝ) : Prop :=
  ∃ K > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ →
    WellPosed a η (-beta χ) ∧ ∀ u, Mild a η (-beta χ) u → ∀ s ∈ a.window, ‖u s‖ ≤ K

/-- A holomorphic continuation of both physical and carrier data on one neighborhood.
Each summand in the two strip estimates has its own upper bound with a common constant.
The symmetric neighborhood also determines the reflected field. -/
def EntranceAt (a : Data) (η : ℝ) (u : Trajectory) (A : Waves) (x Y₀ r K : ℝ) : Prop :=
  (∀ s ∈ Icc (-a.T) (slow a η x), ‖u s‖ ≤ K * Real.sqrt η) ∧
  ∃ (F : Trace) (W : Side → ℂ → C(Space, ℂ)) (w : ℝ), Extension a η u x Y₀ w F ∧
    (∀ i, AnalyticOnNhd ℂ (W i) (strip x Y₀ w) ∧
      ∀ t : ℝ, |t - x| < w → ∀ X, W i t X = A i t X) ∧
    ∀ z ∈ strip x Y₀ w,
      (∀ i : Side, StripBound r (K * η) fun m =>
        band a η F z i.sign m / (Real.sqrt η : ℂ) - fourierCoeff (W i z) m) ∧
      TailBound a η F z r (K * η * Real.sqrt η) {n | Odd n ∧ |n| ≠ 1} ∧
      (StripBound r (K * η) fun m =>
        band a η F z 0 m / (η : ℂ) ^ 2 + (fhat a m : ℂ) / a.Λ) ∧
      TailBound a η F z r (K * η ^ 3) {n | Even n ∧ n ≠ 0}

/-- The time center can vary in any fixed bounded set. Only nonlinear sections
need a fixed positive margin below the first singularity. -/
def EntranceLaw (a : Data) (χ₀ : ℝ) : Prop :=
  ∀ B > (0 : ℝ), ∀ Y₀ ≥ (0 : ℝ), ∀ h₀ > (0 : ℝ),
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (WellPosed a η 0 ∧ ∀ u, Mild a η 0 u → ∀ x : ℝ, |x| ≤ B →
        EntranceAt a η u (freeWaves a η) x Y₀ r K) ∧
      ∀ χ : ℝ, |χ| ≤ χ₀ → BoundedPair a η χ ∧
        ∀ u, Mild a η (-beta χ) u → ∀ A, CarrierPair a η χ A →
          ∀ x : ℝ, |x| ≤ B → x ≤ tStar a η - h₀ → EntranceAt a η u A x Y₀ r K

end DelayedHopf
