module

public import HopfSolutions.Proof.RecenterWall

/-! Exponential transport estimate for the full translation defect. -/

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


structure Ready (d₀ : Settings a χ₀ h₀ g₀) (b : Setup) (η B : ℝ) : Prop where
  wide : Wide a b
  enter : ∀ F, Shape a b η d₀.D F → F.rad b η F.left ∈ Ioc 0 (initialRoom a d₀.r)
  init : cost b η (startCost d₀.r d₀.M) ≤ Real.exp (-reserve a χ₀ B/η)
  source : cost b η (topCost a χ₀) ≤ Real.exp (-reserve a χ₀ B/η)

omit e in
lemma ready (ha : a.Valid) (hc : 0 ≤ χ₀) (hr : Wide a b) (hf : d₀.Fits B b) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Ready d₀ b η B := by
  have hd := (max_le_iff.mp hf.degree).1
  filter_upwards [entry_radius ha d₀.base.1 hf.Rpos hf.limit d₀.D,
    cost_small hd (startCost_pos d₀.base.1 d₀.price).le,
    cost_small hd (topCost_pos ha hc).le] with η h₁ h₂ h₃
  exact ⟨hr,h₁,h₂,h₃⟩

lemma costs (q : Ready d₀ b η B) (hw : ξ ∈ S₀) :
    Costs a (reduced b) η F₀ T₀ (field e ξ)
      (fun z => top a η χ X ξ m₀ (e.U ξ z)) (Real.exp (-reserve a χ₀ B/η)) := by
  have hξ := mem_ball_zero_iff.mp hw
  have hs := e.slice hξ
  have h := hs.room
  have hi := (q.enter _ e.board.shape).2
  constructor
  · intro z hz
    rw [half_rad]
    exact ((start_cost e hz hw hi).le q.init).bound
  intro z hz
  have hr := rad_lower F₀ h.Rpos h.ep h.spare hz.2.1
  have hp := Fast.budget_of (h.lower hr).le (hs.small _ ⟨hz,hz.2.1⟩)
  have ht : (F₀).rad b η z.re ≤ a.σ/8 := by
    have hm := rad_drop F₀ b η h.spare hz.1
    have hn := mul_nonneg (mul_pos h.Rpos h.ep).le (sub_nonneg.mpr hz.1)
    unfold initialRoom at hi
    linarith only [hm,hn,hi,h.valid.σ_pos,min_le_right d₀.r a.σ]
  rw [half_rad]
  exact ((top_cost h hr ht hp (hξ.le.trans d₀.small) hs.phase X).le q.source).bound

theorem estimate (q : Ready d₀ b η B) (hw : ξ ∈ S₀) (hz : z ∈ T₀) :
    JetBound m₀ ((F₀).rad b η z.re/2) (Real.exp (-B/η)) (field e ξ z) := by
  have hs := e.slice (mem_ball_zero_iff.mp hw)
  have hu := forced e q.wide hw
  rw [← half_rad]
  exact jet_le (hu.propagate (Real.exp_pos _).le (costs e q hw) hz)
    (compensate hu.phase_nn ⟨hs.room.ep,hs.tiny⟩
      ((sub_le_sub hz.2.1 (le_refl (F₀).left)).trans hs.width))

lemma basic (q : Ready d₀ b η B) (hw : ξ ∈ S₀) (hz : z ∈ T₀) :
    Fast.Budget m₀ (r₀/2) (Real.exp (-B/η)) (field e ξ z) := by
  have h := (e.slice (mem_ball_zero_iff.mp hw)).room
  have hr := rad_lower F₀ h.Rpos h.ep h.spare hz.2.1
  have hp := Fast.budget_of (half_pos (h.lower hr)).le (estimate e q hw hz)
  exact ⟨hp.cut,Fast.narrow_control le_rfl
    ⟨(half_pos (mul_pos h.Rpos h.ep)).le,by gcongr⟩ hp.bound⟩

end Recenter
end DelayedHopf
