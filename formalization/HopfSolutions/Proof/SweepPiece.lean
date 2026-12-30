module

public import HopfSolutions.Proof.SweepLocal

/-! Forced carrier equation with the displaced third-harmonic correction. -/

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

structure Piece (h : Scene a b η χ χ₀ ρ κ C K L H F) (z : ℂ) (p : Patch) (x y : ℝ) : Prop where
  end_mem : z ∈ h.region
  left : F.left ≤ x
  right : y ≤ z.re
  wide : ρ ≤ F.dist a (along z 1 x)
  chart : ∀ s ∈ Icc x y, Atlas.Region a F ρ (along z 1 s) p

def SmallOn (h : Scene a b η χ χ₀ ρ κ C K L H F) (z : ℂ) (p : Patch) (x y : ℝ) :=
  ∀ s ∈ Icc x y, Each (bigDegree b η) (F.rad b η s) (h.Y z p s)
    (provisional η (F.dist a (along z 1 s)))

namespace Piece
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (g : Piece h z p x y)
include g

lemma route : Route a b η χ χ₀ h.B h.X h.ξ F h.G h.U h.V h.endX z 1 (Icc x y) :=
  h.horizontal g.end_mem g.left g.right

lemma cut (hu : u ≤ y) : Piece h z p x u :=
  ⟨g.end_mem,g.left,hu.trans g.right,g.wide,fun s hs => g.chart s ⟨hs.1,hs.2.trans hu⟩⟩

lemma at_s (hs : s ∈ Icc x y) :
    Stage a b η χ (along z 1 s+delta a η h.X h.ξ) κ (F.rad b η s) (F.dist a (along z 1 s)) L
      (h.P p (along z 1 s)) (h.Q p (along z 1 s)) (h.U (along z 1 s)) := by
  have ht := h.stage (g.route.stays hs) (g.chart s hs)
  rwa [(one_slope h.valid).re] at ht

lemma stage_D (hs : s ∈ Icc x y) :
    PacketD (h.P p) (h.Q p (along z 1 s)) (along z 1 s) :=
  h.packetD (g.route.triangle_at hs) (g.chart s hs)

lemma slave (hs : s ∈ Icc x y) (hb : SmallOn h z p x y) :
    let t := along z 1 s
    Mass (bigDegree b η) (F.rad b η s)
      (deviation a η χ (h.P p t) (h.U t))
      (slaveLimit a ρ L * slaveSize η (F.dist a t)) := by
  have hx : x ∈ Icc x y := ⟨le_rfl,hs.1.trans hs.2⟩
  have he := h.start_dev (g.route.stays hx) (g.chart x hx) g.wide
  rw [(one_slope h.valid).re] at he
  have ht := g.cut hs.2
  exact ht.route.slaved h.shape h.gap hs.1 (P₀ := h.P p) (Q₀ := h.Q p)
    (fun r hr => ⟨ht.at_s hr,ht.stage_D hr,hb r ⟨hr.1,hr.2.trans hs.2⟩⟩)
    h.level.entry he

def source (h : Scene a b η χ χ₀ ρ κ C K L H F) (z : ℂ) (p : Patch) (s : ℝ) :=
  let t := along z 1 s
  driftError a η χ h.X (bigDegree b η) (t+delta a η h.X h.ξ) (h.P p t) (h.E p t) (h.U t)

lemma evolve (hs : s ∈ Icc x y) :
    Evolution a η χ (bigDegree b η) (h.P p (along z 1 s)) (source h z p s) (h.Y z p)
      (Icc x y) s := by
  have ht := g.route.triangle_at hs
  exact g.route.carrier_law hs (g.stage_D hs)
    (h.packet ht (g.chart s hs)).system

lemma load (hs : s ∈ Icc x y) (hb : SmallOn h z p x y) :
    Each (bigDegree b η) (F.rad b η s) (source h z p s)
      (forcingLimit a ρ L * price η (F.dist a (along z 1 s))) := by
  have he := h.res (g.route.triangle_at hs) (g.chart s hs)
  rw [(one_slope h.valid).re] at he
  exact (g.at_s hs).inhomogeneous (hb s hs) (h.level.slave h.valid) (g.slave hs hb) he h.X

end Piece

end Sweep
end DelayedHopf
