module

public import HopfSolutions.Proof.PatchReady

/-! The physical solution follows the projected evolution to any prescribed algebraic accuracy. -/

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
local notation "m₁" => (smallDegree η)
local notation "r₁" => (Fast.width η)
local notation "T₀" => (Fast.terminal η)
local notation "r₂" => (b.Rstar*η)
local notation "m₂" => (bigDegree b η)
local notation "A₁" => (K*Real.sqrt η)
local notation "p₃" => (path a b η χ X m₁ U)
local notation "p₄" => (velocity a b η χ X S m₁ U)
local notation "e₁" => (noise (price a K A) η)
local notation "D₁" => (gradCost a*A)
local notation "k₁" => (lossRate a 1 M A)
local notation "V₁" => (fun t => draw m₁ N₁ X (U t))
namespace Ready
variable (pr : Ready a b K A M H C η d) (hi : Amplify.Input a b η χ u X V₀ K P V)
include pr hi

lemma region (ht : T ≤ T₀) (hy : T ≤ C*L η) :
    Region a 1 η (s₁ 0) (s₁ T) (r₁/4) M A H D₁ e₁ (C*L η) (η^d) := by
  have he := hi.small.1
  have hn := base (price_nn hi.kp.le pr.cap a) η
  refine ⟨hi.valid,he,pr.trueCap,hn.1,pr.first,hn.2,pr.edge,
    ⟨by have := width_pos he; positivity,pr.arch⟩,by linarith [pr.narrow],?_,?_,pr.trace⟩
  · intro s hs
    have hv := tick_in he hs
    have ht' : t₁ s ≤ 2/η := by
      rw [le_div_iff₀ he,mul_comm]
      exact (mul_le_mul_of_nonneg_left (hv.2.trans ht) he.le).trans (pr.clock.trans one_le_two)
    simpa only [vertex_tick he] using (hi.clock _ ⟨hv.1,ht'⟩).1
  simp only [fromVertex,mul_zero,add_zero,add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left hy (pow_pos he 4).le

lemma approx (hc : |χ| ≤ 1) (g₁ : Run a b η χ X S m₁ P T U)
    (hs : CoversRange S (limit η)) (hb : ∀ t ∈ Icc 0 T, Budget m₁ r₁ A (U t)) :
    LocalPDE.Approx a η χ X (s₁ 0) (s₁ T) (r₁/2) A e₁ u p₃ p₄ := by
  have hr := hi.mixed.radius
  have he := hi.small.1
  refine ⟨physical_path he hr g₁ hb (half_le_self hr.le),?_,?_⟩
  · intro z hz
    have hv := abs_le.mpr hz
    exact (Patch.initial hi g₁ hs (limit_pos η) (hv.trans (half_le_self hr.le))
      pr.physical (hv.trans pr.initial)).trans (first_le hi.small.2 hi.kp.le pr.cap a)
  intro s ht z hz
  have hv := abs_le.mpr hz
  exact (defect hi.valid hi.small hc g₁ hi.mixed.toConditions hs (limit_pos η)
    (hb _ (tick_in he (mem_Icc_of_Ioo ht))) hv (hv.trans pr.source)).trans
      (equation_le hi.kp.le A a η)

theorem reconstruct (hc : |χ| ≤ 1) (g₁ : Run a b η χ X S m₁ P T U)
    (hs : CoversRange S (limit η)) (hb : ∀ t ∈ Icc 0 T, Budget m₁ r₁ A (U t))
    (hu : LocalPDE.Solution a η χ M H u)
    (ht : T ≤ T₀) (hy : T ≤ C*L η) (ht' : t ∈ Icc 0 T) (hZ : |Z| ≤ r₁/4) :
    ‖u (s₁ t) (X+(Z:Space)) - V₁ t Z‖ ≤ η^d := by
  have he := hi.small.1
  have hr := hi.mixed.radius
  have hg (s) (hv : s ∈ Ioo (s₁ 0) (s₁ T)) (z) (hz : z ∈ Icc (-(r₁/2)) (r₁/2)) :
      ‖LocalPDE.grad (η^2) (p₃ s) z‖ ≤ D₁ :=
    grad_le hr ((abs_le.mpr hz).trans (half_le_self hr.le)) (g₁.kept (t₁ s))
      (hb _ (tick_in he (mem_Icc_of_Ioo hv))) pr.gradient X
  have hm := (slope he a b χ X).monotone
  simpa only [path,tick_vertex he] using compare (pr.approx hi hc g₁ hs hb)
    (pr.region hi ht hy) hc hu hg (t := s₁ t) ⟨hm ht'.1,hm ht'.2⟩
      (Z := Z) (by linarith only [hZ])

end Ready

end Patch
end DelayedHopf
