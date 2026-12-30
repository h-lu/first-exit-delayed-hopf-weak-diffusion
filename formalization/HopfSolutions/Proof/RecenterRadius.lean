module

public import HopfSolutions.Proof.RecenterRegular
public import HopfSolutions.Proof.RecenterPropagation

/-! Propagating the differentiated equation at half the moving spatial radius. -/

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

def reduced (b : Setup) : Setup := {b with Rstar := b.Rstar/2, κ := b.κ/2}

lemma half_rad (F : Frame) (b : Setup) (η t : ℝ) :
    F.rad (reduced b) η t = F.rad b η t/2 := by
  unfold Frame.rad reduced
  cases F.center <;> dsimp only <;> ring

def Wide (a : Data) (b : Setup) := 2*radiusFloor a b.Cstar ≤ b.Rstar

lemma Wide.room (hw : Wide a b) (h : Room a b η) : Room a (reduced b) η :=
  ⟨h.valid,h.small,h.pos,h.normal,h.Cgt,(le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    ((mul_comm ..).trans_le hw),div_nonneg h.spare (by norm_num)⟩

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


lemma forced (ha : Wide a b) (hw : ξ ∈ S₀) :
    Forced a (reduced b) η χ χ₀ X ξ F₀ T₀ (e.U ξ) (field e ξ)
      (fun z => top a η χ X ξ m₀ (e.U ξ z)) := by
  have h := e.slice (mem_ball_zero_iff.mp hw)
  have hb := slab_back a (F₀).left (F₀).right (F₀).right
  have hg := h.solved.2.good
  rw [slab_full] at hg hb
  refine ⟨ha.room h.room,hb,h.phase,fun _ hz => (h.time _ hz).1,hg,?_,regular e hw,
    fun _ hz => short e hz hw,?_⟩
  · intro z hz
    rw [half_rad]
    have hr := h.room.radius_pos F₀ hz.2.1
    exact Fast.narrow_control (m := m₀) le_rfl ⟨(half_pos hr).le,half_le_self hr.le⟩
      (control hr.le (h.small _ ⟨hz,hz.2.1⟩))
  intro z hz t ht i n d hd
  have he := equation e hz hw ht i n hd
  dsimp only [Sweep.coeff] at he
  rw [Sweep.linear_eq] at he
  exact he

end Recenter
end DelayedHopf
