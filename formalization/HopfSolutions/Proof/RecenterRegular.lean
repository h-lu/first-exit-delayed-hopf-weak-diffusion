module

public import HopfSolutions.Proof.RecenterDecay

/-! Continuity and summability of the re-centering error on the closed triangle. -/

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


lemma regular (hw : ξ ∈ S₀) : Good T₀ (field e ξ) := by
  obtain ⟨M,hM,hb⟩ := decay e
  have hg (w) (h : w ∈ S₀) : Good T₀ (e.U w) := by
    have h₁ := (e.slice (mem_ball_zero_iff.mp h)).solved.2.good
    rwa [slab_full] at h₁
  have hv : Good T₀ (e.V ξ) := by
    have h₁ := (e.slice (mem_ball_zero_iff.mp hw)).solved.2.var
    rwa [slab_full] at h₁
  let D := fun z => dz (fun w => e.U w z) ξ
  let c := -Complex.I * deriv (delta a η X) ξ
  have hD : Good T₀ D := by
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp isOpen_ball ξ hw
    refine ⟨?_,M/(r/2),by positivity,fun _ hz => dz_decay (e.holomorphic hz) isOpen_ball
      (half_pos hr) ((closedBall_subset_ball (half_lt_self hr)).trans hs)
      (fun w h => hb w h _ hz)⟩
    intro i n d z hz
    exact derivative_limit (F := fun z w => e.U w z i n d) (h := fun w => e.U w z i n d)
      (K := M*Cells.sqTail n) isOpen_ball hw
      (eventually_mem_nhdsWithin.mono fun z hz => e.holomorphic hz i n d)
      (eventually_mem_nhdsWithin.mono fun z hz w h => hb w h z hz i n d)
      (fun w h => (hg w h).cont i n d z hz)
  have hY : Good T₀ (fun z => dy (e.U ξ z)) :=
    ⟨fun i n d => continuousOn_const.mul ((hg ξ hw).cont i n (d+1)),
      ((m₀:ℝ)+1)*M,by positivity,fun _ hz => dy_bound (hb ξ hw _ hz) (jet e hz hw).cut⟩
  have hV : Good T₀ (fun z => c • e.V ξ z) := by
    obtain ⟨K,hK,hk⟩ := hv.bounded
    exact ⟨fun i n d => continuousOn_const.mul (hv.cont i n d),
      ‖c‖*K,by positivity,fun _ hz => (hk _ hz).smul c⟩
  exact (hD.sub hY).sub hV

end Recenter
end DelayedHopf
