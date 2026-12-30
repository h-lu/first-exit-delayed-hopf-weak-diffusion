module

public import HopfSolutions.Proof.SweepRead
public import HopfSolutions.Proof.FactorBounds

/-! The real slice stays on the enlarged sublevel and agrees with the specified graph. -/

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

omit f₀ in
lemma plus_sub (x y : ℝ) : (x:Space)+((y-x:ℝ):Space) = (y:Space) := by
  rw [← AddCircle.coe_add,add_sub_cancel]

lemma interior (hl : Clock.Local a η b.g₀ r K) (hy : |y-x| < r) (hz : |y-x| < d₀.s) :
    (y:Space) ∈ sublevel a η (3*b.g₀/2) := by
  have hp := f₀.board.shape.margins.pos
  have hx := f₀.near
  obtain ⟨_,_,_,hc⟩ := hl x (Clock.sublevel_mono a η
    (by linarith : b.g₀ ≤ 3*b.g₀) hx)
  have ht := ((Clock.sublevel_iff ..).mp hx).2
  have hh := (le_min_iff.mp (d₀.displaced f₀.board
    (show ‖((y-x:ℝ):ℂ)‖ < d₀.s by rw [Complex.norm_real,Real.norm_eq_abs]; exact hz))).2
  rw [f₀.real_delta hz,plus_sub,Complex.norm_real,Real.norm_eq_abs,← f₀.fit.g] at hh
  apply (Clock.sublevel_iff ..).mpr
  refine ⟨(hc y hy).1,?_⟩
  unfold DelayedHopf.gap at *
  linarith only [ht,(abs_le.mp hh).2]

lemma agrees (h : Scales d₀ b D η) (hy : |y-x| < d₀.s)
    (hsp : Fast.Specified a b η χ u₀ y b.ball) :
    (f₀.mixedValue (y-x:ℝ),f₀.forcedValue (y-x:ℝ)) = signal a b η χ u₀ y := by
  have hp := f₀.produces h hy
  rw [plus_sub] at hp
  exact hsp.2 _ hp

end Family

end Sweep
end DelayedHopf
