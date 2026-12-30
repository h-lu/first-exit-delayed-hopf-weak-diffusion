module

public import HopfSolutions.Proof.PatchTime

/-! Projection and truncation errors in the physical equation on the local spatial patch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Patch

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

open Rebuild
variable {Z R₀ ξ₀ h h₀ g₀ C C₀ C₁ B₁ K₁ : ℝ} {N₀ : ℤ}
variable {F₁ F₂ : ℕ → ℤ → ℂ} {p₁ p₂ : ℤ → ℂ}

local notation "s₁" => (fromVertex a b η χ X)
local notation "N₁" => (N a η)
local notation "F₀" => (Fast.actual a b η χ X)
local notation "R₁" => (Band.force a b η χ X)
local notation "t₁" => (tick a b η χ X)
local notation "p₁'" => (path a b η χ X m U)
local notation "p₂'" => (velocity a b η χ X S m U)
local notation "I₁" => (Icc (s₁ 0) (s₁ T))

lemma smooth (hk : Kept S m P) (N₀ X) :
    ContDiff ℝ 2 (draw m N₀ X P) ∧
      iteratedDeriv 2 (draw m N₀ X P) =
        fun Z => value m N₀ X Z (spaceD N₀ (spaceD N₀ (line P .direct))) :=
  Rebuild.smooth (moments_kept hk .direct 2) (fun d hd n => hk.1 .direct n d hd) .. 

lemma draw_force (ha : a.Valid) (aη χ : ℝ) (b X t m P Z) :
    draw m (N a aη) X (force a b aη χ X t P) Z =
      value m (N a aη) X Z (physical a aη χ X (fromVertex a b aη χ X t) P (0:Jet)) := by
  apply value_eq
  intro d _
  funext n
  rw [fast_physical ha]
  simp [line,force]

lemma scaled (he : 0 < η) (s Z) :
    (eps η:ℂ)*p₂' s Z = partialSum S m N₁ X (R₁ (t₁ s) (U (t₁ s))) Z := by
  simp only [velocity,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,
    mul_one_div_cancel (by exact (pow_pos he 4).ne' : eps η ≠ 0),Complex.ofReal_one,one_mul]

lemma defect (ha : a.Valid) (he : η ∈ Ioc 0 1) (hc : |χ| ≤ χ₀)
    (g₁ : Run a b η χ X S m P T U) (h : Conditions F₀ m r T₁ K c M D)
    (hs : CoversRange S R) (hR : 0 < R) (hb : Budget m r A (U (t₁ s)))
    (hz : |Z| ≤ r/2) (hZ : |Z| ≤ a.σ/4) :
    ‖LocalPDE.defect a η χ X p₁' p₂' s Z‖ ≤ M*A^3/R + charge a χ₀ A*(1/2)^m := by
  have ht := g₁.kept (t₁ s)
  rw [LocalPDE.defect,scaled he.1]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (draw m N₁ X (R₁ (t₁ s) (U (t₁ s))) Z) _).trans
  apply add_le_add
  · rw [norm_sub_rev]
    exact force_bound h hs hR (by linarith [h.radius]) ht hb _
  rw [draw_force ha,vertex_tick he.1,path,(smooth ht _ _).2]
  exact residual ha he hc hb (moments_kept ht _ _) (g₁.real _) h.radius hz hZ _ _

end Patch
end DelayedHopf
