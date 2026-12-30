module

public import HopfSolutions.Proof.RecenterScale

/-! Exponential control of the boundary term in the centre derivative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Recenter

open Tracks Spectral Passage Growth Dependence
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

def startCost (r K : ℝ) := 4*(K*momentSum r)

lemma startCost_pos (hr : 0 < r) (hk : 0 < K) : 0 < startCost r K :=
  mul_pos (by norm_num) (mul_pos hk (momentSum_pos hr))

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


lemma wall_value (hz : z ∈ wall a (F₀).left (F₀).right) (hw : ξ ∈ S₀) :
    field e ξ z = edge m₀ (Modulated.raw a η X ξ e.G (z+delta a η X ξ)) := by
  have hξ := mem_ball_zero_iff.mp hw
  exact entry e.board.sectionData (e.board.side hz hξ)
    (e.board.analytic hξ).differentiableAt.hasDerivAt
    ((isOpen_ball.eventually_mem hw).mono fun _ h =>
      (e.slice (mem_ball_zero_iff.mp h)).sol.solution.start hz)
    ((e.slice hξ).sol.varied.entry hz)

lemma start_cost (hz : z ∈ wall a (F₀).left (F₀).right) (hw : ξ ∈ S₀)
    (hr : (F₀).rad b η (F₀).left ≤ initialRoom a d₀.r) :
    Fast.Budget m₀ ((F₀).rad b η (F₀).left/2) (cost b η (startCost d₀.r d₀.M))
      (field e ξ z) := by
  have hξ := mem_ball_zero_iff.mp hw
  have h := (e.slice hξ).room
  have hh := rad_lower F₀ h.Rpos h.ep h.spare (hz.1.1.trans hz.1.2.1)
  have h₀ := h.lower hh
  have h₁ : ‖ξ‖ ≤ d₀.r := by linarith only [hξ,d₀.width,d₀.base.1]
  have h₂ : (F₀).rad b η (F₀).left ≤ d₀.r/4 := by
    unfold initialRoom at hr
    linarith only [hr,d₀.base.1,min_le_left d₀.r a.σ]
  have ht := e.board.sectionData
  have hb := start_size ht (Section.wall_strip (half_pos ht.extension.1)
    e.board.shape.height.le hz) d₀.base.1 d₀.half d₀.price h.pos h₁
    (e.board.small hξ) ⟨h₀.le,h₂⟩ (m₀+1)
  rw [wall_value e hz hw]
  apply (extra h₀ (Fast.budget_of h₀.le hb)).le
  have hk := d₀.price
  have hs := momentSum_pos d₀.base.1
  have hc := h.Cgt
  have he := h.ep
  have hη : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr h.small.2
  unfold cost startCost
  conv_rhs => rw [mul_assoc]
  have hd := degree_loss' h hh
  gcongr
  exact mul_le_of_le_one_left hk.le hη

end Recenter
end DelayedHopf
