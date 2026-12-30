module

public import HopfSolutions.Proof.SweepAxis

/-! Uniform factorization windows and real continuity for the two actual readouts. -/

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

variable {h₀ g₀ : ℝ}

variable {d₀ : Settings a χ₀ h₀ g₀}
namespace Family
variable (f₀ : Family d₀ b η χ B x u₀ A W v)
include f₀ 

open Metric

variable (h : Scales d₀ b D η) (hl : Clock.Local a η b.g₀ r K)
  (hs : ∀ X ∈ sublevel a η (3*b.g₀/2), Fast.Specified a b η χ u₀ X b.ball)
include h hl hs

lemma window (hc : 0 < χ₀) (hR : R ≤ r) (hw : R < d₀.s) :
    Factor.Window a b η χ u₀ x R (Sweep.projectCost d₀ b + mixCost d₀ b D)
      (fun z => f₀.mixedValue (z-x)) := by
  have hh {z : ℂ} (hz : z ∈ closedBall (x:ℂ) R) : ‖z-x‖ < d₀.s :=
    (show ‖z-x‖ ≤ R by simpa only [mem_closedBall,dist_eq_norm] using hz).trans_lt hw
  refine ⟨⟨fun z hz => (f₀.mixed_hol h _ (mem_ball_zero_iff.mpr (hh hz))).comp
    (f := fun z : ℂ => z-x) (analyticAt_id.sub analyticAt_const),fun z hz =>
      f₀.bound h hc (hh hz)⟩,fun y hy => ?_⟩
  have h₀ := f₀.interior hl (hy.trans_le hR) (hy.trans hw)
  refine ⟨h₀,?_⟩
  rw [← Complex.ofReal_sub]
  exact congrArg Prod.fst (f₀.agrees h (hy.trans hw) (hs y h₀))

lemma smooth (hr : 0 < r) :
    ContinuousAt (fun y : ℝ => (signal a b η χ u₀ y).2) x := by
  have h₁ : ContinuousAt (fun y : ℝ => ((y-x:ℝ):ℂ)) x := by fun_prop
  have h₂ : ((x-x:ℝ):ℂ) ∈ ball (0:ℂ) d₀.s := by simpa using d₀.positive
  have hc := (f₀.forced_hol _ h₂).continuousAt.comp (f := fun y : ℝ => ((y-x:ℝ):ℂ)) h₁
  apply hc.congr
  filter_upwards [ball_mem_nhds x (lt_min hr d₀.positive)] with y hy
  rw [mem_ball,Real.dist_eq,lt_min_iff] at hy
  exact congrArg Prod.snd (f₀.agrees h hy.2 (hs y (f₀.interior hl hy.1 hy.2)))

end Family

end Sweep
end DelayedHopf
