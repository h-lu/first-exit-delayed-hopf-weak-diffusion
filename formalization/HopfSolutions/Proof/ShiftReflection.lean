module

public import HopfSolutions.Proof.ShiftMismatch

/-! Reflection of the complex mixed path by uniqueness. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Shift

open Tracks Spectral Passage Growth Dependence Recenter
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

variable {Y Z : ℝ → Jet} {T : ℝ} {π₀ : Channel → ℤ → ℂ}

open Fast
variable {G₁ : Fast.System} {k₁ : ℕ}
variable {Φ : ℂ → ℝ → Jet}

lemma budget_rev (hp : Fast.Budget m r A P) : Fast.Budget m r A (rev P) := by
  refine ⟨fun i n d hd => by simp [rev,hp.cut _ _ _ hd],fun i S => ?_⟩
  apply le_trans _ (hp.bound i.other (S.image (fun n => -n)))
  rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
  simp [freq,line,rev,pnorm]

lemma path_rev (h : Fast.Path I m r A Y) : Fast.Path I m r A (fun t => rev (Y t)) :=
  ⟨fun i n d => (h.cont i.other (-n) d).star,fun _ ht => budget_rev (h.budget _ ht)⟩

lemma rhs_rev (a : Data) (η χ : ℝ) (X : Space) (x : ℝ) (ξ : ℂ) (t : ℝ) (P : Jet) (i n d) :
    rhs (model a η χ X x ξ) t (rev P) i n d =
      conj (rhs (model a η χ X x (conj ξ)) t P i.other (-n) d) := by
  rw [model_rhs,Modulated.rhs_rev,model_rhs]
  simp only [rev,Initial.sectionTime,map_add,map_mul,map_pow,Complex.conj_ofReal,
    Sweep.delta_flip]

lemma solution_rev (a : Data) (η χ : ℝ) (X : Space) (x : ℝ) (ξ : ℂ)
    (h : (model a η χ X x (conj ξ)).Solves m T P Y) :
    (model a η χ X x ξ).Solves m T (rev P) (fun t => rev (Y t)) := by
  intro i n d hd
  have hh := h i.other (-n) d hd
  refine ⟨?_,fun t ht => ?_⟩
  · simpa [Fast.start,datum,rev,apply_ite] using congrArg conj hh.1
  change HasDerivWithinAt _ (rhs (model a η χ X x ξ) t (rev (Y t)) i n d) _ _
  rw [rhs_rev]
  exact (hh.2 t ht).star

open Sweep Metric
variable {A₀ : Waves} {W₀ : Space → Factors} {v : Quad} {u₀ : Trajectory}
variable {h₀ g₀ : ℝ} {d₀ : Settings a χ₀ h₀ g₀}
variable (e : Family d₀ b η χ B X u₀ A₀ W₀ v)
local notation "F₀" => (frame a b η χ X)
local notation "T₀" => (triangle a (Frame.left F₀) (Frame.right F₀))
local notation "S₀" => (ball (0:ℂ) d₀.s)
local notation "m₀" => (bigDegree b η)
local notation "r₀" => (b.Rstar*η)
include e

local notation "D₀" => (smallDegree η)
local notation "z₀" => ((Fast.tip a b η χ X:ℝ):ℂ)
local notation "U₀" => (fun w => e.U w z₀)
local notation "P₀" => (fun w => Fast.projection a b η χ X (e.U w))
local notation "c₀" => (deriv (delta a η X) ξ)
local notation "s₀" => (Initial.sectionTime a η (z₀+delta a η X ξ))

open Fast
local notation "Φ₀" => (fun w => fastSolution a b η χ X w (e.U w))
local notation "A₁" => (b.ball/2*Real.sqrt η)
local notation "C₁" => (Fast.rateCost a D*Real.sqrt η)
local notation "M₁" => (Fast.cubicCost χ₀)
local notation "H₁" => (η^2*Fast.forcingCost a)
local notation "r₁" => (Fast.width η)
local notation "T₁" => (Fast.terminal η)
local notation "G₁" => (model a η χ X z₀ ξ)
local notation "J₁" => (jump P₀ Φ₀)
local notation "K₁" => (4/d₀.s)

local notation "Q₁" => (scaled η P₀ Φ₀)
local notation "E₁" => (remainderCost a b B M₁ K₁ η)
local notation "L₁" => (5*lip a M₁)
local notation "Z₁" => (Sweep.projectCost d₀ b + Sweep.mixCost d₀ b D)

lemma proj_rev (hw : ξ ∈ S₀) : P₀ ξ = rev (P₀ (conj ξ)) := by
  have hz := mem_ball_zero_iff.mp hw
  have h := e.slice hz
  have ht := axis h.room.valid e.contains
  have hh := h.symmetry (e.slice (by simpa using hz)) (show z₀ ∈ slab a (F₀).left
    (F₀).right (F₀).right from ⟨ht,ht.2.1⟩)
  simp only [reflect,Complex.conj_ofReal] at hh
  funext i n d
  by_cases hd : d ≤ D₀ <;> simp [Fast.projection,truncate,hd,hh,rev]

lemma mixed_rev (h : Range d₀ b D B η) (hw : ξ ∈ S₀) (ht : t ∈ Icc 0 T₁) :
    Φ₀ ξ t = rev (Φ₀ (conj ξ) t) := by
  have hz := mem_ball_zero_iff.mp hw
  have h₁ := e.small h.scale hz
  have h₂ := e.small h.scale (ξ := conj ξ) (by simpa)
  have hh := solution_rev a η χ X (Fast.tip a b η χ X) ξ h₂.solves
  rw [← proj_rev e hw] at hh
  exact h₁.unique h₁.half h₁.path (path_rev h₂.path) h₁.solves hh ht

lemma other_value (h : Range d₀ b D B η) (hw : ξ ∈ S₀) :
    Q₁ ξ .reflected 0 0 = conj (e.mixedValue (conj ξ)) := by
  rw [scaled_zero,← scaled_value e,scaled_zero]
  have h₁ := proj_rev e hw
  have h₂ := mixed_rev e h hw (left_mem_Icc.mpr (terminal_nn η))
  dsimp only at h₁ h₂
  rw [h₁,h₂]
  simp [Fast.mismatch,rev,Channel.other]

end Shift
end DelayedHopf
