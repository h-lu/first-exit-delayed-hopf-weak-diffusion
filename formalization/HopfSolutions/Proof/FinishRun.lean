module

public import HopfSolutions.Proof.FinishImprove

/-! Data fixed before continuation, with the same unknowns and the same angular series on every slab. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Completion

open Passage Tracks Spectral Carrier Scaled Modal Segment ZeroMode
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}
variable {D Y w₀ R₀ M₀ : ℝ} {n : ℤ} {q : Bool} {u₀ : Trajectory} {J₀ : DiskFlow.Pair}

structure Run (a : Data) (b : Setup) (η χ χ₀ B ρ κ C K L H : ℝ) (X : Space)
    (F : Frame) (G : Trace) (U V : ℂ → Jet) (W : Space → Factors) (v : Quad) where
  D : ℝ
  A : Waves
  attached : F = frame a b η χ X
  shape : Shape a b η D F
  size : Atlas.Size a b.h₀ ρ
  level : Levels a χ₀ ρ κ C K L H
  room : spatialFloor a b.Cstar H ≤ b.Rstar
  gap : required a b χ₀ ρ C K L H ≤ b.Kstar
  spare : ∀ t ∈ triangle a F.left F.right, 8*F.rad b η t.re ≤ κ*F.dist a t
  tune : ∀ t ∈ triangle a F.left F.right, Detuning a η L t
  continued : ContinuedFamily a η χ A W
  cover : Atlas.Cover a η χ W v X F ρ κ C
  data : Construction a b η χ χ₀ B X F G U V
  start : ∀ t ∈ wall a F.left F.right, Edge.Start a η χ W v X
    (bigDegree b η) t (F.rad b η t.re) K (U t)
  disk : κ ≤ a.σ/2
  reserve : Reserve a C K
  defect : Real.exp (-B/η) ≤ η^3

namespace Run
variable (e : Run a b η χ χ₀ B ρ κ C K L H X F G U V W v)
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
  have hy := Completion.spare e.shape.valid hr hw.le (e.spare _ ht.1) e.disk
  have hp : Atlas.Region a F ρ t .outer :=
    far e.size (Or.inl (start_left e.shape e.size ht.2))
  have hk := e.spare _ ht.1
  have hv := model_size (e.cover.patch ht.1 hp).self_of_nhds (mul_pos e.level.disk hr.rp)
    ⟨hw.le,by linarith only [hw,hk]⟩ (bigDegree b η)
  exact strict hw hr (he.solution.short t ht.1) e.level.Kpos
    (start_odd h₀ hh hw.le hr hx e.reserve.field e.reserve.carrier hv)
    (start_even e.shape.valid h₀ hh hy hr hx e.reserve)

lemma budget (ht : t ∈ triangle a F.left F.right) (hg : gauge a b η K F U t ≤ 0) :
    Budget η (F.dist a t) (bigDegree b η) (F.rad b η t.re) K (U t) :=
  Measurements.budget e.data ht (e.range ht) e.level.field hg

lemma slice (hx : ∀ z ∈ slab a F.left F.right x, gauge a b η K F U z ≤ 0) :
    Slice a b η χ χ₀ B X F G U V x :=
  ⟨e.data,fun t ht => unclipped (e.budget ht.1 (hx t ht)) (e.data.sol.solution.short _ ht.1)
    (tiny_base e.shape e.level e.gap ht.1)⟩

def scene (hx : ∀ z ∈ slab a F.left F.right x, gauge a b η K F U z ≤ 0) :
    Scene a b η χ χ₀ ρ κ C K L H F :=
  ⟨X,e.A,W,v,G,U,V,B,e.D,x,e.attached,e.shape,e.size,e.level,e.room,(max_le_iff.mp e.gap).1,
    e.spare,e.tune,e.continued,e.cover,e.slice hx,e.start,fun _ ht => e.budget ht.1 (hx _ ht)⟩

lemma ready (hx : ∀ z ∈ slab a F.left F.right x, gauge a b η K F U z ≤ 0) :
    ZeroMode.Prepared (e.scene hx) :=
  ⟨e.disk,e.reserve.source,e.defect,(max_le_iff.mp (max_le_iff.mp e.gap).2).1⟩

lemma improves (hx : ∀ z ∈ slab a F.left F.right x, gauge a b η K F U z ≤ 0)
    (ht : t ∈ slab a F.left F.right x) : gauge a b η K F U t < 0 := by
  change gauge a b η K F (e.scene hx).U t < 0
  exact Slab.improve (t := t) (e.ready hx) e.reserve e.gap ht

theorem extended :
    ∀ z ∈ slab a F.left F.right F.right, gauge a b η K F U z ≤ 0 := by
  have hh := continuation e.shape.valid (Measurements.cont e.data e.shape K)
    (fun _ ht => e.strict_start ht) (fun _ _ hx _ ht => e.improves hx ht)
  exact fun _ hz => (hh _ hz.1).le

lemma local_bounds (hm : localCost a b χ₀ ρ C K L H ≤ M) :
    LocalBounds a b η χ W v X F U ρ M := (e.ready e.extended).local_bounds rfl hm

lemma on_axis (hm : physicalCost ρ K ≤ M) (hs : s ∈ Icc F.left F.right) :
    JetBound (bigDegree b η) (F.rad b η s) (M*Real.sqrt η) (U s) := by
  have ht := axis e.shape.valid hs
  have hr : middle a F ρ (s:ℂ) := by
    right
    rw [Complex.ofReal_im,abs_zero]
    linarith [e.size.pos,(lt_min_iff.mp (lt_min_iff.mp e.size.small).2).2]
  exact physical (e.budget ht (e.extended _ ⟨ht,hs.2⟩)) (e.data.sol.solution.short _ ht)
    e.size.pos (far e.size hr) hm
end Run

end Completion
end DelayedHopf
