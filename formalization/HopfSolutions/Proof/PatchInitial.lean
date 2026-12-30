module

public import HopfSolutions.Proof.PatchGradient

/-! Angular and Taylor truncation of the physical data at the vertex. -/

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

lemma draw_cut (hr : 0 < r) (hz : |Z| ≤ r/2) (hp : Budget m r A P) (N₀ X d) :
    ‖draw d N₀ X (truncate d P) Z - draw m N₀ X P Z‖ ≤ A*(1/2)^d := by
  have hh : draw d N₀ X (truncate d P) Z = draw d N₀ X P Z := by
    apply value_eq
    intro j hj
    funext n
    simp [line,truncate,hj]
  rw [hh]
  let f := collapsed N₀ X Z (line P .direct)
  have h₁ (j) (hj : m < j) : f j = 0 := by
    simp [f,collapsed,Rebuild.synth,line,hp.cut _ _ _ hj]
  have hs : HasSum (fun j => f j*(Z:ℂ)^j) (draw m N₀ X P Z) := by
    apply hasSum_sum_of_ne_finset_zero (s := Finset.range (m+1))
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [h₁ j (by omega),zero_mul]
  apply Rebuild.tail hs hz _ d
  intro j
  by_cases hj : j ≤ m
  · exact (pnorm_point hr.le hj f).trans (collapsed_bound (hp.bound _) hr N₀ X Z)
  rw [h₁ _ (lt_of_not_ge hj),norm_zero,zero_mul]
  exact hp.nn

lemma start (g₁ : Run a b η χ X S m P T U) (N₀ Z) :
    draw m N₀ X (U 0) Z = partialSum S m N₀ X P Z := by
  rw [finite (g₁.kept 0)]
  apply Finset.sum_congr rfl
  intro n hn
  rw [item,item]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  exact congrArg (fun y => y*(Z:ℂ)^d) (g₁.init .direct n hn d
    (Nat.le_of_lt_succ (Finset.mem_range.mp hd)))

local notation "s₁" => (fromVertex a b η χ X)
local notation "N₁" => (N a η)
local notation "F₀" => (Fast.actual a b η χ X)
local notation "R₁" => (Band.force a b η χ X)
local notation "t₁" => (tick a b η χ X)
local notation "p₁'" => (path a b η χ X m U)
local notation "p₂'" => (velocity a b η χ X S m U)
local notation "I₁" => (Icc (s₁ 0) (s₁ T))
local notation "m₁" => (smallDegree η)
local notation "r₁" => (Fast.width η)
local notation "T₀" => (Fast.terminal η)
local notation "r₂" => (b.Rstar*η)
local notation "m₂" => (bigDegree b η)
local notation "A₁" => (K*Real.sqrt η)
local notation "p₃" => (path a b η χ X m₁ U)
local notation "p₄" => (velocity a b η χ X S m₁ U)

lemma initial (h : Amplify.Input a b η χ u X V₀ K P V)
    (g₁ : Run a b η χ X S m₁ P T U) (hs : CoversRange S R) (hR : 0 < R)
    (hz : |Z| ≤ r₁) (hw : 0 < r₂) (hZ : |Z| ≤ r₂/4) :
    ‖p₃ (s₁ 0) Z - LocalPDE.lift X u (s₁ 0) Z‖ ≤
      A₁/R + (A₁*(1/2)^m₁ + Real.exp (-1/η)) := by
  obtain ⟨J,hJ,hp,hu⟩ := h.touch
  rw [path,tick_vertex h.small.1,start g₁]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (draw m₁ N₁ X P Z) _).trans
  apply add_le_add
  · rw [norm_sub_rev]
    exact truncate_error h.mixed.radius hz hs hR (h.initial.bound _) _ _
  rw [hp]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (draw m₂ N₁ X J Z) _).trans
  apply add_le_add (draw_cut hw (by linarith) hJ ..)
  rw [norm_sub_rev]
  exact hu Z hZ

end Patch
end DelayedHopf
