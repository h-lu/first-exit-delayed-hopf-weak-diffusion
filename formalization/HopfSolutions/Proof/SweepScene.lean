module

public import HopfSolutions.Proof.SweepProjection

/-! A controlled slab of a single translated solution and its conjugate displacement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Passage Tracks Spectral Carrier Scaled Modal
open DelayedHopf.Growth hiding amp part
open Segment

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c ξ : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}

variable {n : ℤ}

structure Start (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad) (X : Space) (ξ : ℂ)
    (m : ℕ) (t : ℂ) (r K : ℝ) (J : Jet) : Prop where
  central : ∀ i j, pnorm m r (carriers η J i j -
    Moving.field a η χ W v X ξ .outer t i j) ≤ K*η
  zero : ∀ i, pnorm m r (bottom η J i - Modulated.forced a X ξ i) ≤ K*η
  high : ∀ q, Control m r freq (tail q η J) (K*η)

lemma Board.initial {D L₀ σ w₀ K₀ : ℝ} {P : DiskFlow.Pair} {u₀ : Trajectory} {G : Trace}
    (h : Board a b η χ X F A W v G P u₀ D ρ L₀ M σ κ H w₀ R K₀ s)
    (ht : t ∈ wall a F.left F.right) (hz : ‖ξ‖ < s) (hs : s ≤ a.σ/4)
    (hr : r ∈ Icc 0 (R/2/2)) (hk : 2*K₀ ≤ K) (m : ℕ) :
    Start a η χ W v X ξ m t r K (start a η X ξ m G t) := by
  have hv : 2*(K₀*η) ≤ K*η := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk h.shape.pos.le
  refine ⟨fun i j => (h.carrier ht hz hr m i j).trans hv,
    fun i => (h.zero ht hz hs hr m i).trans hv,?_⟩
  intro q i S
  exact (high_wall h.sectionData h.shape.pos h.rp (h.side ht hz)
    (hz.le.trans (by linarith [h.width,h.rp] : s ≤ R/2)) hr X m q i S).trans hv

structure Scene (a : Data) (b : Setup) (η χ χ₀ ρ κ C K L H : ℝ) (F : Frame) where
  X : Space
  ξ : ℂ
  center : ‖ξ‖ ≤ a.σ/4
  A : Waves
  W : Space → Factors
  v : Quad
  G : Trace
  U : ℂ → Jet
  V : ℂ → Jet
  B : ℝ
  D : ℝ
  endX : ℝ
  attached : F = frame a b η χ X
  shape : Shape a b η D F
  size : Atlas.Size a b.h₀ ρ
  level : Levels a χ₀ ρ κ C K L H
  room : spatialFloor a b.Cstar H ≤ b.Rstar
  gap : 2 ≤ b.Kstar
  spare : ∀ t ∈ triangle a F.left F.right, 8*F.rad b η t.re ≤ κ*F.dist a t
  tune : ∀ t ∈ triangle a F.left F.right, Detuning a η L (t+delta a η X ξ)
  continued : ContinuedFamily a η χ A W
  cover : Moving.Cover a η χ W v X ξ F ρ κ C
  slice : Slice a b η χ χ₀ B X ξ F G U V endX
  start : ∀ t ∈ wall a F.left F.right, Start a η χ W v X ξ
    (bigDegree b η) t (F.rad b η t.re) K (U t)
  budget : ∀ t ∈ slab a F.left F.right endX,
    Budget η (F.dist a t) (bigDegree b η) (F.rad b η t.re) K (U t)

namespace Scene
variable (h : Scene a b η χ χ₀ ρ κ C K L H F)

def region := slab a F.left F.right h.endX
def P (p : Patch) := Moving.field a η χ h.W h.v h.X h.ξ p
def Q (p : Patch) := Moving.velocity a η χ h.W h.v h.X h.ξ p
def E (p : Patch) := Moving.residual a η χ h.W h.v h.X h.ξ p
def Y (z : ℂ) (p : Patch) := passageError η (h.P p) h.U z
def distance (z : ℂ) (p : Patch) (s : ℝ) := Field.distance a η χ h.X (along z 1 s) p
def ref (z : ℂ) (p : Patch) (s : ℝ) := Moving.axis a η χ h.X h.ξ (along z 1 s) p

include h
lemma valid : a.Valid := h.shape.valid
lemma hr : Room a b η := h.slice.room
lemma ep : 0 < η := h.hr.ep
lemma beta_bound : ‖beta χ‖ ≤ L := (Field.beta_cap h.slice.phase).trans h.level.beta
lemma range (ht : t ∈ triangle a F.left F.right) : Range η (F.dist a t) :=
  ⟨h.ep,h.shape.dist_eta h.gap ht,dist_cap ..⟩

lemma wpos (ht : t ∈ triangle a F.left F.right) : 0 < F.rad b η t.re :=
  h.hr.radius_pos _ ht.2.1
lemma rpos (ht : t ∈ triangle a F.left F.right) : 0 < κ*F.dist a t :=
  mul_pos h.level.disk (h.range ht).rp
lemma wmem (ht : t ∈ triangle a F.left F.right) :
    F.rad b η t.re ∈ Ioc 0 (κ*F.dist a t/2) :=
  ⟨h.wpos ht,by linarith only [h.wpos ht,h.spare t ht]⟩

lemma horizontal (hz : z ∈ h.region) (hx : F.left ≤ x) (hy : y ≤ z.re) :
    Route a b η χ χ₀ h.B h.X h.ξ F h.G h.U h.V h.endX z 1 (Icc x y) :=
  ⟨h.slice,rfl,fun _ hs => (slab_back ..).stays hz (one_slope h.valid)
    ⟨hx.trans hs.1,hs.2.trans hy⟩⟩

lemma on_route (hz : z ∈ h.region) (hx : F.left ≤ x) (hy : y ≤ z.re) :
    OnRoute a b η F h.U z 1 (Icc x y) K := by
  intro s hs
  have hh := h.budget _ ((h.horizontal hz hx hy).stays hs)
  rwa [(one_slope h.valid).re] at hh

lemma tail (ht : t ∈ h.region) (q : Bool) :
    Mass (bigDegree b η) (F.rad b η t.re) (Scaled.tail q η (h.U t))
      (L*η*amp (F.dist a t)^(order q)) := by
  have hs := one_slope h.valid
  have hg := (h.start _ (foot hs ht.1)).high q
  rw [hs.re] at hg
  have hu := (h.horizontal ht le_rfl le_rfl).high_bound h.shape h.gap ht.1.1
    (h.on_route ht le_rfl le_rfl) hg
  rw [along_top] at hu
  exact hu.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.level.high h.ep.le)
    (pow_pos (h.range ht.1).ap _).le)
end Scene

end Sweep
end DelayedHopf
