module

public import HopfSolutions.Proof.AmpStart

/-! Closing the free-component error by comparison with the integrated bound. -/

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

local notation "F₀" => (actual a b η χ X)
local notation "P₀" => (plateau a η)
local notation "s₁" => (fromVertex a b η χ X)
local notation "z₀" => (Logistic.model a.p P₀ χ ζ)
local notation "U₀" => (fun s => single (z₀ s))
local notation "e₀" => (fun s => Logistic.defect a.p P₀ (s₁ s) (‖z₀ s‖^2))
local notation "G₀" => (fun s => single ((e₀ s:ℂ)*z₀ s))
local notation "Y₀" => (U - V - U₀)
local notation "E₀" => (fun s => total S m r (Y₀ s))
local notation "D₀" => (fun s => cubic (U s) - cubic (V s) - cubic (U₀ s))

local notation "w₀" => (Logistic.ray a.p x)
local notation "C₀" => (growthCost K)
local notation "L₁" => (lossBound a.p C₀ √η T₁ δ)
local notation "m₁" => (smallDegree η)
local notation "r₁" => (Fast.width η)
local notation "T₀" => (Fast.terminal η)

namespace Start
variable (h₀ : Start a b η χ X S m r K c M H B T₁ P V ζ x δ)
include h₀
variable (hT : T ≤ T₁) (g₀ : Run a b η χ X S m P T U)
include hT g₀

lemma cost (ht : t ∈ Icc 0 T) : Budget m r (E₀ t+√η*x) (Y₀ t) :=
  residual_budget h₀.solution.radius (g₀.kept _) (h₀.mixed ⟨ht.1,ht.2.trans hT⟩).cut
    (h₀.tails _ ⟨ht.1,ht.2.trans hT⟩) h₀.zero

lemma different (ht : t ∈ Icc 0 T) (hh : E₀ t ≤ w₀ t) :
    Support E₀ (Icc 0 T) t ((a.p+rate a.p C₀ √η x t)*E₀ t + C₀*√η*w₀ t) := by
  have hi : t ∈ Icc 0 T₁ := ⟨ht.1,ht.2.trans hT⟩
  have hs := h₀.solution
  have hd := gain h₀.valid h₀.ep g₀ hs.toConditions hs.solves h₀.heat ht (hT.trans h₀.time)
    (h₀.mixed hi) (h₀.cost hT g₀ ht) (h₀.scalar_le t) (h₀.radial _ hi)
  exact hd.le ((h₀.stage hi hh).price h₀.drift hs.cubic h₀.beta
    ⟨(h₀.mixed hi).nn,h₀.small⟩ le_rfl)

lemma continuous : ContinuousOn E₀ (Icc 0 T) := by
  have hi : Icc 0 T ⊆ Icc 0 (terminal η) := Icc_subset_Icc_right (hT.trans h₀.time)
  apply total_cont
  intro i n d
  have hc : ContinuousOn (fun s => U₀ s i n d) (Icc 0 T) := fun s _ =>
    (single_deriv (Logistic.model_deriv h₀.valid.p_pos (h₀.valid.plateau_pos h₀.ep)
      0 χ ζ s) i n d).continuousAt.continuousWithinAt
  exact ((g₀.cont i n d).sub ((h₀.solution.path.cont i n d).mono hi)).sub hc

omit hT in
lemma start : E₀ 0 ≤ δ*x := by
  apply le_trans _ h₀.error
  exact le_of_eq (total_congr (fun i n hn d hd => by
    simp only [Pi.sub_apply,g₀.init _ _ hn _ hd]) r)

lemma estimate (ht : t ∈ Icc 0 T) : E₀ t ≤ L₁*w₀ t := by
  have hi := h₀.shorter ⟨g₀.positive,hT⟩
  have hh := hi.error (h₀.continuous hT g₀) h₀.nonneg (h₀.start g₀)
    ((h₀.short_loss hT).trans_lt h₀.improve) (fun _ => h₀.different hT g₀) t ht
  exact hh.trans (mul_le_mul_of_nonneg_right (h₀.short_loss hT) (hi.ray_pos t).le)

lemma improved (ht : t ∈ Icc 0 T) : E₀ t ≤ w₀ t :=
  (h₀.estimate hT g₀ ht).trans (mul_le_of_le_one_left (h₀.window.ray_pos t).le h₀.improve.le)

end Start

end Amplify
end DelayedHopf
