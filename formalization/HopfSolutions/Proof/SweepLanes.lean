module

public import HopfSolutions.Proof.SweepCarrier

/-! Reflection and entrance estimates for the complete fundamental packet. -/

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

open Scaled
omit h in
lemma mirror_wall (ht : t ∈ wall a x y) : conj t ∈ wall a x y :=
  ⟨Passage.mirror ht.1,by rw [Complex.conj_re,ht.2]⟩

lemma field_flip (ht : t ∈ wall a F₀.left F₀.right) (hz : ‖z‖ < s) (j : Side) (d : ℕ) :
    Moving.field a η χ W v X z .outer t .reflected j d =
      conj (Moving.field a η χ W v X (conj z) .outer (conj t) .direct j d) := by
  have ht' := mirror_wall ht
  refine on_disk (φ := fun e => Moving.field a η χ W v X e .outer t .reflected j d)
    (ψ := fun e => conj (Moving.field a η χ W v X (conj e) .outer (conj t) .direct j d))
    (fun _ he => (h.view ht (mem_ball_zero_iff.mp he)).analytic ..) ?_ ?_ hz
  · intro e he
    exact reflected_an ((h.view ht' (by simpa using mem_ball_zero_iff.mp he :
      ‖conj e‖ < s)).analytic .direct j d)
  filter_upwards [ball_mem_nhds (0:ℝ) h.sp] with x hx
  have hx' : |x| < s := by simpa using mem_ball_zero_iff.mp hx
  have hx'' : ‖(x:ℂ)‖ < s := by simpa
  rw [Complex.conj_ofReal,(h.view ht hx'').physical_field (hx'.trans_le h.lift),
    (h.view ht' hx'').physical_field (hx'.trans_le h.lift)]
  rw [← clock_conj a η X x,← map_add,clock_conj]
  exact Edge.mirror (g := fun y : ℝ => extended a W (X+(x:Space)+(y:Space))
    (conj (t+clock a η X x)) .direct j) d

lemma carrier (ht : t ∈ wall a F₀.left F₀.right) (hz : ‖z‖ < s)
    (hr : r ∈ Icc 0 (R/2/2)) (m : ℕ) (i j) :
    Growth.pnorm m r (carriers η (start a η X z m F t) i j -
      Moving.field a η χ W v X z .outer t i j) ≤ 2*(K*η) := by
  apply Edge.pbound (half_pos h.rp) hr.1 hr.2
  intro d hd
  cases i
  · exact h.band_error ht hz hd j
  have hh := h.band_error (mirror_wall ht) (z := conj z) (by simpa) hd j
  rw [← Complex.norm_conj] at hh
  rw [Pi.sub_apply,h.field_flip ht hz,start_conj]
  simpa only [carriers,lane,rev,Channel.other,neg_neg,map_sub,map_div₀,Complex.conj_ofReal] using hh

end Board

end Sweep
end DelayedHopf
