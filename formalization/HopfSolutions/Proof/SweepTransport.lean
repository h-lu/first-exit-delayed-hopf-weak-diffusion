module

public import HopfSolutions.Proof.SweepTranslate

/-! Real displaced members of the analytic family solve the exact transport problem. -/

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

lemma real_delta (hx : |x| < d₀.s) :
    delta a η X x = ((tx a η (X+(x:Space))-tx a η X : ℝ):ℂ) := by
  rw [f₀.board.real_shift hx,Mobile.clock,Complex.ofReal_sub]

lemma left (x : ℝ) :
    xi b (tx a η (X+(x:Space))) = (F₀).left+(tx a η (X+(x:Space))-tx a η X) := by
  rw [frame,ite_eq_left f₀.near]
  dsimp [xi]
  ring

lemma right (x : ℝ) :
    xf a b η χ (tx a η (X+(x:Space))) =
      (F₀).right+(tx a η (X+(x:Space))-tx a η X) := by
  rw [frame,ite_eq_left f₀.near]
  dsimp [xf,shifted]
  ring

lemma radius (x : ℝ) (z : ℂ) :
    DelayedHopf.radius a b η χ (tx a η (X+(x:Space))) z.re =
      (F₀).rad b η (z-((tx a η (X+(x:Space))-tx a η X : ℝ):ℂ)).re := by
  rw [frame,ite_eq_left f₀.near]
  simp only [Frame.rad,DelayedHopf.radius,Complex.sub_re,Complex.ofReal_re,xf,shifted]
  congr 2 <;> first | ring1 | (congr 2; ring)

lemma transport (hx : |x| < d₀.s) :
    Transport a b η χ (X+(x:Space)) u₀ f₀.G (fun z => f₀.U x (z-delta a η X x)) := by
  have hz : ‖(x:ℂ)‖ < d₀.s := by simpa
  let s := tx a η (X+(x:Space))-tx a η X
  have hs : delta a η X x = (s:ℂ) := f₀.real_delta hx
  have hb := f₀.board.small hz
  rw [hs,Complex.norm_real,Real.norm_eq_abs] at hb
  have h₀ := f₀.board.shape
  have hm := move_section f₀.board.sectionData.extension hb h₀.height.le
  have hv := f₀.slice hz
  have hg := hv.solved.2.good
  rw [slab_full] at hg
  unfold Transport
  dsimp only
  rw [f₀.left x,f₀.right x,hs]
  apply Tracks.transport h₀.valid h₀.pos (add_lt_add_left h₀.ordered s) hm
    (move_good hg s) _ (move_exact hs hv.solved.1)
  refine ⟨1,zero_lt_one,fun z h => ?_⟩
  rw [f₀.radius x z]
  have hh := move_back h
  exact hv.small _ ⟨hh,hh.2.1⟩

end Family


namespace Family
variable {d₀ : Settings a χ₀ h₀ g₀} (f₀ : Family d₀ b η χ B X u₀ A W v)
include f₀

lemma endpoint (hx : |x| < d₀.s) :
    (xf a b η χ (tx a η (X+(x:Space))) : ℂ) - delta a η X x =
      ((frame a b η χ X).right:ℂ) := by
  rw [f₀.real_delta hx,f₀.right x,Complex.ofReal_add,add_sub_cancel_right]

end Family
end Sweep
end DelayedHopf
