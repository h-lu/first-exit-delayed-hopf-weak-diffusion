module

public import HopfSolutions.Proof.SweepSeries

/-! A common disk for the moving entrance and its analytic comparison fields. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Tracks Cells Passage Spectral Modulated
variable {a : Data} {b : Setup} {η r s c A B C D R L χ χ₀ K κ ρ Y w x y M : ℝ}
variable {X : Space} {i : Channel} {j : Side} {n : ℤ} {m k d : ℕ} {z t e ξ : ℂ}
variable {U V G H : ℂ → Jet} {F : Trace} {F₀ : Frame} {J : Jet} {S : Set ℂ}
variable {P : DiskFlow.Pair} {u : Trajectory} {A₀ : Waves} {W : Space → Factors} {v : Quad}
open Metric Mobile Taylor
variable {D H σ L₀ : ℝ}

structure Board (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (F₀ : Frame)
    (A₀ : Waves) (W : Space → Factors) (v : Quad) (F : Trace) (P : DiskFlow.Pair)
    (u : Trajectory) (D ρ L₀ A σ κ H w R K s : ℝ) : Prop where
  shape : Shape a b η D F₀
  outer : Atlas.Size a b.h₀ ρ
  pair : CarrierPair a η χ A₀
  cont : ContinuedFamily a η χ A₀ W
  sheets : Sheets a η χ W v X F₀ ρ L₀ σ H
  shift : Shift (clock a η X) L₀ A
  kp : 0 < κ
  radius : κ ≤ L₀/4
  time : A*κ < σ
  sectionData : Section.Record a η χ F₀.left (3*a.Y/2) w R K u A₀ F P
  rp : 0 < R
  sp : 0 < s
  width : s ≤ R/2/2
  lift : s ≤ L₀/2
  room : A*s ≤ w/2

namespace Board
variable (h : Board a b η χ X F₀ A₀ W v F P u D ρ L₀ A σ κ H w R K s)
include h

lemma small (hz : ‖z‖ < s) : ‖delta a η X z‖ ≤ w/2 :=
  (delta_bound h.shift ((hz.le.trans h.lift).trans (half_le_self h.shift.pos.le))).trans
    ((mul_le_mul_of_nonneg_left hz.le h.shift.cost.le).trans h.room)

lemma side (ht : t ∈ wall a F₀.left F₀.right) (hz : ‖z‖ < s) :
    t+delta a η X z ∈ strip F₀.left (3*a.Y/2) w :=
  strip_add h.sectionData.extension.1
    (Section.wall_strip (half_pos h.sectionData.extension.1) h.shape.height.le ht) (h.small hz)

lemma analytic (hz : ‖z‖ < s) : AnalyticAt ℂ (delta a η X) z :=
  (ext_data h.shift.disk ((hz.trans_le h.lift).trans (half_lt_self h.shift.pos))).1

lemma all (hz : ‖z‖ < s) :
    Moving.Cover a η χ W v X z F₀ ρ κ H :=
  Moving.cover h.shape.valid h.cont h.sheets h.shift h.kp h.radius h.time
    (fun _ ht => h.shape.dist_pos ht) (hz.trans_le h.lift)

lemma view (ht : t ∈ wall a F₀.left F₀.right) (hz : ‖z‖ < s) :
    Moving.View a η χ W v X z .outer t L₀ A (σ*F₀.dist a t) (κ*F₀.dist a t) (F₀.dist a t) H := by
  have hp := h.shape.dist_pos ht.1
  refine ⟨⟨h.shape.valid,⟨_,h.cont⟩,h.shift.pos,fun w hw =>
    h.sheets.outer t ht.1 (Edge.wall_outer h.shape h.outer ht) w
      (by simpa only [dist_eq_norm] using (mem_ball.mp hw).le)⟩,
    ⟨h.shift,mul_pos h.kp hp,(mul_le_of_le_one_right h.kp.le (dist_cap ..)).trans h.radius,
      by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right h.time hp⟩,hz.trans_le h.lift⟩

lemma branch (ht : t ∈ wall a F₀.left F₀.right) (hx : |x| < s) (hy : |y| ≤ κ*ρ) :
    onBranch a η (X+(x:Space)+(y:Space)) (t+clock a η X x) := by
  have hx' : ‖(x:ℂ)‖ < L₀/2 := by simpa using hx.trans_le h.lift
  have hy' : ‖(y:ℂ)‖ ≤ κ*F₀.dist a t := by
    simpa using hy.trans (mul_le_mul_of_nonneg_left (Edge.wall_outer h.shape h.outer ht) h.kp.le)
  have q := h.view ht (by simpa : ‖(x:ℂ)‖ < s)
  have hd := q.bend.inside t hx' hy'
  have hb := q.bend.small hx' hy'
  rw [← Complex.ofReal_add] at hd hb
  rw [Complex.norm_real,Real.norm_eq_abs] at hb
  have hd' := (q.pieces _ hd).domain (x+y) hb.le
  rw [ext_real h.shift.disk (by linarith [h.lift,h.shift.pos] : |x| < L₀),
    ext_real h.shift.disk hb, sub_add_cancel,
    AddCircle.coe_add,← add_assoc] at hd'
  exact hd'

end Board

end Sweep
end DelayedHopf
