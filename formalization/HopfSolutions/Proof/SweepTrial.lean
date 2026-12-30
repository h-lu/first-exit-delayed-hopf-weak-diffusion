module

public import HopfSolutions.Proof.SweepImprove

/-! Simultaneous continuation of the two solutions by the maximum of their two gauges. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Passage Tracks Carrier Scaled Modal
open DelayedHopf.Growth hiding amp part
open Segment
open Spectral hiding second

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c ξ : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}

variable {n : ℤ}

open ZeroMode
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

open Completion
variable {D Y w₀ R₀ M₀ : ℝ} {q : Bool} {u₀ : Trajectory} {J₀ : DiskFlow.Pair}

structure Trial (a : Data) (b : Setup) (η χ χ₀ B ρ κ C K L H : ℝ) (X : Space) (ξ : ℂ)
    (F : Frame) (G : Trace) (U V : ℂ → Jet) (W : Space → Factors) (v : Quad) where
  center : ‖ξ‖ ≤ a.σ/4
  D : ℝ
  A : Waves
  attached : F = frame a b η χ X
  shape : Shape a b η D F
  size : Atlas.Size a b.h₀ ρ
  level : Levels a χ₀ ρ κ C K L H
  room : spatialFloor a b.Cstar H ≤ b.Rstar
  gap : required a b χ₀ ρ C K L H ≤ b.Kstar
  spare : ∀ t ∈ triangle a F.left F.right, 8*F.rad b η t.re ≤ κ*F.dist a t
  tune : ∀ t ∈ triangle a F.left F.right, Detuning a η L (t+delta a η X ξ)
  continued : ContinuedFamily a η χ A W
  cover : Moving.Cover a η χ W v X ξ F ρ κ C
  data : Construction a b η χ χ₀ B X ξ F G U V
  start : ∀ t ∈ wall a F.left F.right, Start a η χ W v X ξ
    (bigDegree b η) t (F.rad b η t.re) K (U t)
  disk : κ ≤ a.σ/4
  reserve : Reserve a C K
  defect : Real.exp (-B/η) ≤ η^3

namespace Trial
variable (e : Trial a b η χ χ₀ B ρ κ C K L H X ξ F G U V W v)
include e

lemma range (ht : t ∈ triangle a F.left F.right) : Range η (F.dist a t) :=
  ⟨e.shape.pos,e.shape.dist_eta (max_le_iff.mp e.gap).1 ht,dist_cap ..⟩

lemma strict_start (ht : t ∈ wall a F.left F.right) : gauge a b η K F U t < 0 := by
  have he := e.data.sol
  have hr := e.range ht.1
  have hw := e.data.room.radius_pos F ht.1.2.1
  have hx := tiny_base e.shape e.level e.gap ht.1
  have hh := he.solution.good.lines ht.1
  have h₀ := e.start t ht
  have hy := Sweep.spare e.shape.valid hr hw.le (e.spare _ ht.1) e.disk
  have hp : Atlas.Region a F ρ t .outer :=
    far e.size (Or.inl (start_left e.shape e.size ht.2))
  have hk := e.spare _ ht.1
  have hv := Moving.model_size (e.cover.patch ht.1 hp) (mul_pos e.level.disk hr.rp)
    ⟨hw.le,by linarith only [hw,hk]⟩ (bigDegree b η)
  exact strict hw hr (he.solution.short t ht.1) e.level.Kpos
    (start_odd h₀ hh hw.le hr hx e.reserve.field e.reserve.carrier hv)
    (start_even e.shape.valid e.center h₀ hh hy hr hx e.reserve)

lemma budget (ht : t ∈ triangle a F.left F.right) (hg : gauge a b η K F U t ≤ 0) :
    Budget η (F.dist a t) (bigDegree b η) (F.rad b η t.re) K (U t) :=
  Measurements.budget e.data ht (e.range ht) e.level.field hg

lemma slice (hx : ∀ z ∈ slab a F.left F.right x, gauge a b η K F U z ≤ 0) :
    Slice a b η χ χ₀ B X ξ F G U V x :=
  ⟨e.data,fun t ht => unclipped (e.budget ht.1 (hx t ht)) (e.data.sol.solution.short _ ht.1)
    (tiny_base e.shape e.level e.gap ht.1)⟩

def scene (hx : ∀ z ∈ slab a F.left F.right x, gauge a b η K F U z ≤ 0) :
    Scene a b η χ χ₀ ρ κ C K L H F :=
  ⟨X,ξ,e.center,e.A,W,v,G,U,V,B,e.D,x,e.attached,e.shape,e.size,e.level,e.room,(max_le_iff.mp e.gap).1,
    e.spare,e.tune,e.continued,e.cover,e.slice hx,e.start,fun _ ht => e.budget ht.1 (hx _ ht)⟩

lemma ready (hx : ∀ z ∈ slab a F.left F.right x, gauge a b η K F U z ≤ 0) :
    Sweep.Prepared (e.scene hx) :=
  ⟨e.disk,e.reserve.source,e.defect,(max_le_iff.mp (max_le_iff.mp e.gap).2).1⟩

variable {U' V' : ℂ → Jet}

lemma improves (e' : Trial a b η χ χ₀ B ρ κ C K L H X (conj ξ) F G U' V' W v)
    (hx : ∀ z ∈ slab a F.left F.right x, gauge a b η K F U z ≤ 0)
    (hy : ∀ z ∈ slab a F.left F.right x, gauge a b η K F U' z ≤ 0)
    (ht : t ∈ slab a F.left F.right x) : gauge a b η K F U t < 0 := by
  have hp : Paired (e.scene hx) :=
    paired (h := e.scene hx) (k := e'.scene hy) (e'.ready hy)
      (Eq.refl X) rfl (Eq.refl x) ((e.slice hx).symmetry (e'.slice hy))
  change gauge a b η K F (e.scene hx).U t < 0
  exact Slab.improve (h := e.scene hx) (t := t) (e.ready hx) hp e.reserve e.gap ht

theorem extended (e' : Trial a b η χ χ₀ B ρ κ C K L H X (conj ξ) F G U' V' W v) :
    ∀ z ∈ slab a F.left F.right F.right, gauge a b η K F U z ≤ 0 ∧ gauge a b η K F U' z ≤ 0 := by
  have ec : Trial a b η χ χ₀ B ρ κ C K L H X (conj (conj ξ)) F G U V W v := by simpa
  have hh := continuation e.shape.valid
    ((Measurements.cont e.data e.shape K).sup (Measurements.cont e'.data e'.shape K))
    (fun _ ht => max_lt (e.strict_start ht) (e'.strict_start ht))
    (fun _ _ hx _ ht => max_lt
      (e.improves e' (fun _ h => (max_le_iff.mp (hx _ h)).1)
        (fun _ h => (max_le_iff.mp (hx _ h)).2) ht)
      (e'.improves ec (fun _ h => (max_le_iff.mp (hx _ h)).2)
        (fun _ h => (max_le_iff.mp (hx _ h)).1) ht))
  exact fun _ hz => max_le_iff.mp (hh _ hz.1).le

end Trial

end Sweep
end DelayedHopf
