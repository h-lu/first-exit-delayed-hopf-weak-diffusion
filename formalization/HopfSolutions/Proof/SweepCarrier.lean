module

public import HopfSolutions.Proof.SweepAgreement

/-! Complex displacement of both incident bands, with the same weighted strip error. -/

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
lemma band_error (ht : t ∈ wall a F₀.left F₀.right) (hz : ‖z‖ < s) (hd : d ≤ m) (j : Side) :
    ‖carriers η (start a η X z m F t) .direct j d -
      Moving.field a η χ W v X z .outer t .direct j d‖*(R/2)^d ≤ K*η := by
  let Z (e : ℂ) := t+delta a η X e
  let g (e : ℂ) (l : ℤ) := band a η F (Z e) j.sign l / (Real.sqrt η:ℂ) -
    fourierCoeff (P j (Z e)) l
  have hb (e : ℂ) (he : ‖e‖ < s) : StripBound R (K*η) (g e) :=
    (h.sectionData.norm _ (h.side ht he)).1 j
  have hg (l) : AnalyticOnNhd ℂ (fun e => g e l) (ball (0:ℂ) s) := by
    intro e he
    have hn := mem_ball_zero_iff.mp he
    have ha : AnalyticAt ℂ Z e := analyticAt_const.add (h.analytic hn)
    have hw := h.side ht hn
    have hP := ((DelayedHopf.coeff l).analyticAt _).comp
      (((h.sectionData.carrier j).1 _ hw).comp (f := Z) ha)
    have hx : AnalyticAt ℂ (fun e => band a η F (Z e) j.sign l / (Real.sqrt η:ℂ)) e := by
      unfold band
      split
      · exact ((h.sectionData.extension.2.1 _ _ hw).comp (f := Z) ha).div_const
      exact analyticAt_const
    exact hx.sub hP
  have heq : carriers η (start a η X z m F t) .direct j d -
      Moving.field a η χ W v X z .outer t .direct j d = sample (g z) X z d := by
    refine on_disk (φ := fun e => carriers η (start a η X e m F t) .direct j d -
      Moving.field a η χ W v X e .outer t .direct j d)
      (ψ := fun e => sample (g e) X e d) ?_ (sample_analytic h.rp h.width hg
        (fun e he => hb e (mem_ball_zero_iff.mp he)) X d) ?_ hz
    · intro e he
      have hr := mem_ball_zero_iff.mp he
      exact ((start_center h.sectionData (h.side ht hr) (h.analytic hr) m .direct j.sign d).div_const (c := (Real.sqrt η:ℂ))).sub ((h.view ht hr).analytic .direct j d)
    filter_upwards [ball_mem_nhds (0:ℝ) h.sp] with x hx
    have hx' : |x| < s := by simpa using mem_ball_zero_iff.mp hx
    have hs := hb x (by simpa)
    let Y := X+(x:Space)
    have hu : ∃ C, StripBound R C (fourierCoeff (P j (Z x))) := by
      refine ⟨_,?_,le_rfl⟩
      apply hs.1.congr_cofinite
      filter_upwards [(offsets a η).eventually_cofinite_notMem] with l hl
      simp [g,band,hl]
    obtain ⟨C,hC⟩ := hu
    rw [h.real_carrier ht hx',evaluated,Edge.recover hC h.rp Y,carriers,start,seed_real,
      entry,truncate,ite_eq_left hd,lane,initialJet]
    have hv := (Edge.finite_band a η F (Z x) j.sign (Real.sqrt η) Y d).sub
      (Edge.series hC h.rp Y d).1.hasSum
    exact (hv.congr_fun (g := Edge.four (g x) Y d)
      (fun l => by simp only [g,Edge.four,sub_mul])).tsum_eq.symm
  rw [heq]
  exact sample_bound (hb _ hz) (hz.le.trans (by linarith [h.width,h.rp])) h.rp _ _

end Board

end Sweep
end DelayedHopf
