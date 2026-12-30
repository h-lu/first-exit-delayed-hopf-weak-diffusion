module

public import HopfSolutions.Proof.SweepOutput

/-! Both displaced readouts come from the same real transport and mixed solution. -/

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
variable (f₀ : Family d₀ b η χ B X u₀ A W v)
local notation "F₀" => (frame a b η χ X)
include f₀

open Fast Metric

lemma fast_real (hx : |x| < d₀.s) :
    fast a b η χ X x = actual a b η χ (X+(x:Space)) := by
  have hv : vertex a b η χ X x = (tip a b η χ (X+(x:Space)):ℂ) := by
    rw [vertex,← Fast.endpoint f₀.near,← f₀.endpoint hx,sub_add_cancel]
    rfl
  have hs : Modulated.supply a X x = Fast.source a (X+(x:Space)) :=
    funext fun i => funext fun d => Modulated.supply_real ..
  rw [fast,hv,hs]
  rfl

lemma projected_real (hx : |x| < d₀.s) :
    Fast.projection a b η χ (X+(x:Space)) (fun z => f₀.U x (z-delta a η X x)) =
      Fast.projection a b η χ X (f₀.U x) := by
  simp only [Fast.projection,tip,f₀.endpoint hx,Fast.endpoint f₀.near]

lemma produces (h : Scales d₀ b D η) (hx : |x| < d₀.s) :
    Produces a b η χ u₀ (X+(x:Space)) b.ball (f₀.mixedValue x,f₀.forcedValue x) := by
  have hs := f₀.small h (show ‖(x:ℂ)‖ < d₀.s by simpa)
  rw [f₀.fast_real hx] at hs
  apply produces_iff.mpr
  refine ⟨_,_,f₀.transport hx,?_⟩
  rw [f₀.projected_real hx]
  refine ⟨_,mixed_of_small h.env.small.1 hs,?_⟩
  rw [mixedValue,forcedValue,fastSolution,f₀.fast_real hx,Modulated.supply_real]
  rfl

end Family

end Sweep
end DelayedHopf
