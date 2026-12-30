module

public import HopfSolutions.Proof.SweepBoard

/-! The real displacement moves the full section with the clock, keeping time fixed for each jet. -/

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
namespace Board
open Metric Mobile Taylor
variable {D H σ L₀ : ℝ}
variable (h : Board a b η χ X F₀ A₀ W v F P u D ρ L₀ A σ κ H w R K s)
include h

lemma real_shift (hx : |x| < s) :
    delta a η X x = clock a η X x :=
  delta_real h.shift ((hx.trans_le h.lift).trans (half_lt_self h.shift.pos))

lemma agrees (ht : t ∈ wall a F₀.left F₀.right) (hx : |x| < s) (hy : |y| ≤ κ*ρ) (j : Side) :
    P j (t+clock a η X x) (X+(x:Space)+(y:Space)) =
    extended a W (X+(x:Space)+(y:Space)) (t+clock a η X x) .direct j := by
  let E := X+(x:Space)+(y:Space)
  let c := tx a η (X+(x:Space)) - tx a η X
  have hc : clock a η X x = c := by simp [clock,c]
  have hx' : ‖(x:ℂ)‖ < s := by simpa
  have h₀ : (F₀.left:ℂ) ∈ wall a F₀.left F₀.right :=
    ⟨axis h.shape.valid (left_mem_Icc.mpr h.shape.ordered.le),rfl⟩
  have ha : AnalyticOnNhd ℂ (fun z => P j (z+clock a η X x) E) (wall a F₀.left F₀.right) := by
    intro z hz
    have hs := h.side hz hx'
    rw [h.real_shift hx] at hs
    exact ((ContinuousMap.evalCLM ℂ (M := ℂ) E).analyticAt _ |>.comp
      ((h.sectionData.carrier j).1 _ hs)).comp (f := fun z => z+clock a η X x)
        (analyticAt_id.add analyticAt_const)
  have hb : AnalyticOnNhd ℂ (fun z => extended a W E (z+clock a η X x) .direct j)
      (wall a F₀.left F₀.right) :=
    fun _ hz => (Edge.branch_an h.cont (h.branch hz hx hy) j).comp
      (f := fun z => z+clock a η X x) (analyticAt_id.add analyticAt_const)
  refine Theta.real_germ ha hb (Section.wall_convex ..).isPreconnected h₀ ?_ ht
  have h₁ := h.small hx'
  rw [h.real_shift hx,hc,Complex.norm_real,Real.norm_eq_abs] at h₁
  filter_upwards [ball_mem_nhds F₀.left (half_pos h.sectionData.extension.1)] with r hr
  rw [mem_ball,Real.dist_eq] at hr
  have hm : |r+c-F₀.left| < w := by
    rw [add_sub_right_comm]
    exact (abs_add_le ..).trans_lt (by linarith)
  rw [hc,← Complex.ofReal_add]
  exact ((h.sectionData.carrier j).2 _ hm _).trans
    (Edge.extended_real h.shape.valid h.pair h.cont _ j _).symm

lemma real_carrier (ht : t ∈ wall a F₀.left F₀.right) (hx : |x| < s) (j : Side) :
    Moving.field a η χ W v X x .outer t .direct j =
      coef (fun y : ℝ => P j (t+delta a η X x) (X+(x:Space)+(y:Space))) := by
  rw [(h.view ht (by simpa : ‖(x:ℂ)‖ < s)).physical_field (hx.trans_le h.lift),h.real_shift hx]
  apply coef_eq
  filter_upwards [ball_mem_nhds (0:ℝ) (mul_pos h.kp h.outer.pos)] with y hy
  exact (h.agrees ht hx (by simpa using (mem_ball_zero_iff.mp hy).le : |y| ≤ κ*ρ) j).symm

end Board

end Sweep
end DelayedHopf
