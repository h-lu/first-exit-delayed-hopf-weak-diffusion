module

import HopfStatements
import Mathlib.Tactic.NormNum

/-!
Regression tests for encoding conventions only. They import no Challenge or Solution
and state no result about first exit, singularities, transfer or approximation errors.
-/
open DelayedHopf MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

set_option autoImplicit false
noncomputable section

-- The same period and probability measure are used by the Fourier and RMS interfaces.
example : dx = (AddCircle.haarAddCircle : Measure (AddCircle (2 * π))) := rfl
example (c : ℝ) : (∫ _ : Space, c ∂dx) = c := by simp [dx]
example (u : Trajectory) (t : ℝ) :
    observe .rms u t = Real.sqrt (∫ X : Space, ‖u t X‖ ^ 2 ∂dx) := rfl
example (u : Trajectory) (t : ℝ) : observe .peak u t = ‖u t‖ := rfl

-- The set is a singleton and the time domain is the nonnegative half-line.
example (j : Observer) (u : Trajectory) (ρ : ℝ) :
    hitTime j u ρ = ⊤ ↔ ∀ s : ℝ, 0 ≤ s → observe j u s ≠ ρ := by
  exact hittingAfter_eq_top_iff

-- Both ends of the tie convention, including a non-tie next to the switching point.
example : oddNear 4 = 3 := by norm_num [oddNear]
example : oddNear (9 / 2) = 5 := by norm_num [oddNear]
example : oddNear 0 = -1 := by norm_num [oddNear]
example (a : Data) (η : ℝ) (x : Space) (h : arrival a η x = ⊤) (r : ℝ) :
    x ∉ sublevel a η r := by simp [sublevel, h]

-- A zero coefficient has its own branch even though real inversion is total in Lean.
example (a : Data) (b : Setup) (η χ h : ℝ) (u : Trajectory) (e : Extraction) (X : Space)
    (hz : amplitude a b η χ u e X = 0) :
    profile a b η χ u e h X = 0 := by simp [profile, hz]
example (a : Data) (b : Setup) (η χ h : ℝ) (u : Trajectory) (e : Extraction) (X : Space)
    (hc : X ∉ sublevel a η b.g₀) :
    profile a b η χ u e h X = 0 := by simp [profile, hc]

-- Signs of the two characteristic velocities and of the reflected harmonic.
example (a : Data) : velocity a .direct 0 = 1 - Complex.I * a.p := by
  simp [velocity, Channel.coeff]
example (a : Data) : velocity a .reflected 0 = 1 + Complex.I * a.p := by
  simp [velocity, Channel.coeff, sub_eq_add_neg]
example (a : Data) (i : Channel) (n : ℤ) (hn : n ≠ 0) :
    velocity a i n = 1 := by simp [velocity, hn]
example (a : Data) (η : ℝ) (F : Trace) (z : ℂ) (X : Space) (n : ℤ) (d : ℕ) :
    initialJet a η F z X .reflected n d = conj (bandTaylor a η F (conj z) X (-n) d) := rfl

-- The exceptional ratios are restricted to the open interval, unlike the arc estimate.
example : (0 : ℝ) ∉ exceptional := by simp [exceptional]
example : (1 : ℝ) ∉ exceptional := by simp [exceptional]

-- Local-system indexing. No claim of existence or accuracy is used here.
example : signAt .direct 1 = .plus := by simp [signAt]
example : signAt .reflected 1 = .minus := by simp [signAt]
example : signAt .reflected (-1) = .plus := by simp [signAt]
example (a : Data) (x y : ℝ) (t : ℂ) :
    Frame.dist ⟨x, y, none⟩ a t = 1 := rfl
example (b : Setup) (x y η r : ℝ) :
    Frame.rad ⟨x, y, none⟩ b η r = b.Rstar * η * (1 + y - r) := by
  simp [Frame.rad]
example (a : Data) (b : Setup) (η χ z : ℝ) (X : Space) (h : X ∈ sublevel a η b.g₀) :
    (frame a b η χ X).rad b η z = radius a b η χ (tx a η X) z := by
  simp [frame, h, Frame.rad, radius]
example (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (h : arrival a η X = ⊤) :
    (frame a b η χ X).center = none := by
  simp [frame, sublevel, h]
