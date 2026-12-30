module

public import HopfSolutions.Proof.RecenterMagnitude
public import HopfSolutions.Proof.SweepProject

/-! Differentiation along the moving characteristics on the full displacement disk. -/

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

lemma jet (hz : z ∈ T₀) (hw : ξ ∈ S₀) :
    Fast.Budget m₀ r₀ 1 (e.U ξ z) := by
  have hs := e.slice (mem_ball_zero_iff.mp hw)
  have h := hs.room
  have hr := rad_lower F₀ h.Rpos h.ep h.spare hz.2.1
  have hp := mul_pos h.Rpos h.ep
  have h₀ := Fast.budget_of (hp.trans_le hr).le (hs.small _ ⟨hz,hz.2.1⟩)
  exact ⟨h₀.cut,Fast.narrow_control le_rfl ⟨hp.le,hr⟩ h₀.bound⟩

lemma flow (hz : z ∈ T₀) (hw : ξ ∈ S₀) (ht : t ∈ Icc (F₀).left z.re) (i n d) :
    let l := along z (velocity a i n)
    HasDerivWithinAt (fun s => e.U ξ (l s) i n d)
      (drift (Sweep.coeff a b η χ X ξ) (l t) (e.U ξ (l t)) i n d) (Icc (F₀).left z.re) t := by
  have hs := e.slice (mem_ball_zero_iff.mp hw)
  exact (hs.solved.1.law hs.solved.2.good).direction hs.room.valid
    (slab_back ..) ⟨hz,hz.2.1⟩ ht i n d

lemma vertical (hz : z ∈ T₀) (hw : ξ ∈ S₀) (ht : t ∈ Icc (F₀).left z.re) (i n d) :
    let l := along z (velocity a i n)
    let q := Sweep.coeff a b η χ X ξ
    HasDerivWithinAt (fun s => e.V ξ (l s) i n d)
      (linear q (l t) (e.U ξ (l t)) (e.V ξ (l t)) i n d +
        Complex.I*q.timePart (e.U ξ (l t)) i n d) (Icc (F₀).left z.re) t := by
  have hs := e.slice (mem_ball_zero_iff.mp hw)
  have hd := hs.solved.2.vert z ⟨hz,hz.2.1⟩ t ht i n d
  simpa only [variations,linear,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_assoc] using hd

end Recenter
end DelayedHopf
