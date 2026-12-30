module

public import HopfSolutions.Proof.AmpPlateau

/-! One set of vertex data for the angular evolution and physical reconstruction. -/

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

open Completion Emission
variable {V₀ : Variations}

def origin (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (X : Space) :=
  ((η^(8/3:ℝ):ℝ):ℂ) * (signal a b η χ u X).1

lemma origin_norm (he : 0 < η) (a b χ u X) :
    ‖origin a b η χ u X‖ = η^(8/3:ℝ)*‖(signal a b η χ u X).1‖ := by
  rw [origin,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

def Touch (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (X : Space) (P : Jet) (K : ℝ) :=
  ∃ J, Budget (bigDegree b η) (b.Rstar*η) (K*√η) J ∧ P = truncate (smallDegree η) J ∧
    ∀ Z : ℝ, |Z| ≤ b.Rstar*η/4 →
      ‖u (fromVertex a b η χ X 0) (X+(Z:Space)) -
        Rebuild.value (bigDegree b η) (N a η) X Z (line J .direct)‖ ≤ Real.exp (-1/η)

structure Input (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (X : Space)
    (V₀ : Variations) (K : ℝ) (P : Jet) (V : ℝ → Jet) : Prop where
  valid : a.Valid
  small : η ∈ Ioc 0 1
  size : 1 ≤ K
  phase : |χ| ≤ K
  clock : ∀ t ∈ Icc 0 (2/η),
    fromVertex a b η χ X t ∈ a.window ∧
    |fromVertex a b η χ X t - plateau a η| ≤ K*η^2
  heat : heatCost a*(K*√η) ≤ 1
  real : rev P = P
  stable : rev (V 0) = V 0
  initial : Budget (smallDegree η) (width η) (K*√η) P
  moment : ∃ L₀ ≥ (0:ℝ), Shift.Moment (smallDegree η) (width η) (terminal η) V 2 L₀
  mixed : Shift.Solution (actual a b η χ X) (smallDegree η) (width η) (terminal η)
    (heatCost a) (K*√η) K (η^2*K) (K*√η) P V
  read : P .direct 0 0 - V 0 .direct 0 0 = origin a b η χ u X
  change : variation η P V = V₀ η χ u X
  touch : Touch a b η χ u X P K

lemma enlarge (h : Shift.Solution F m r T K c M H B P V)
    (hc : c ≤ x) (hm : M ≤ y) (hh : H ≤ z) (hb : B ≤ w) :
    Shift.Solution F m r T K x y z w P V :=
  ⟨⟨h.time,h.radius,h.heat,h.cont,h.drift.trans hc,fun t ht i n =>
    (h.cost t ht i n).trans (mul_le_mul_of_nonneg_right hc (freq_pos n).le),
    h.cubic.trans hm,fun i => (h.factor i).trans hm,fun i => (h.source i).le hh⟩,
    h.path.le hb,h.solves⟩

end Amplify
end DelayedHopf
