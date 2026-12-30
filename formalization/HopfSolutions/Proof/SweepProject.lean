module

public import HopfSolutions.Proof.SweepAnalytic
public import HopfSolutions.Proof.FastRead
public import HopfSolutions.Proof.DependFast

/-! The smaller projection at the vertex is holomorphic and retains both budgets. -/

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

lemma contains : tip a b η χ X ∈ Icc (F₀).left (F₀).right := by
  rw [← Fast.endpoint f₀.near]
  exact ⟨f₀.board.shape.ordered.le,le_rfl⟩

lemma proj_hol : Dependence.Hol (ball 0 d₀.s)
    (fun z => projection a b η χ X (f₀.U z)) := by
  intro i n d
  by_cases hd : d ≤ smallDegree η
  · simp only [Fast.projection,truncate,ite_eq_left hd]
    exact f₀.holomorphic (axis f₀.board.shape.valid f₀.contains) i n d
  simp only [Fast.projection,truncate,ite_eq_right hd]
  exact differentiableOn_const _

lemma projected (hz : ‖ξ‖ < d₀.s)
    (hm : smallDegree η ≤ bigDegree b η) (hr : r ∈ Icc 0 η) :
    Fast.Budget (smallDegree η) r (physicalCost d₀.ρ d₀.K * √η) (projection a b η χ X (f₀.U ξ)) := by
  have ht := f₀.contains
  have hd := (f₀.slice hz).room
  have hw := hr.2.trans ((le_mul_of_one_le_left hd.ep.le hd.Rgt.le).trans
    (rad_lower _ hd.Rpos hd.ep hd.spare ht.2))
  have hp := f₀.on_axis hz le_rfl ht
  exact cut_control hr.1 (narrow_control hm ⟨hr.1,hw⟩ (control (hr.1.trans hw) hp))

lemma projected_even (hz : ‖ξ‖ < d₀.s)
    (hm : smallDegree η ≤ bigDegree b η) (hr : r ∈ Icc 0 η) :
    Fast.Budget (smallDegree η) r (η^2*d₀.K) (evenPart (projection a b η χ X (f₀.U ξ))) := by
  have ht := f₀.contains
  have hd := (f₀.slice hz).room
  have hw := hr.2.trans ((le_mul_of_one_le_left hd.ep.le hd.Rgt.le).trans
    (rad_lower _ hd.Rpos hd.ep hd.spare ht.2))
  have hi := axis f₀.board.shape.valid ht
  have hh := f₀.budget hz hi
  have hf := (hh.even.smul ((η:ℂ)^2)).bound
  rw [even_scale hd.ep,norm_pow,Complex.norm_real,Real.norm_of_nonneg hd.ep.le,
    Complex.ofReal_re] at hf
  rw [Fast.projection,even_cut]
  exact cut_control hr.1 (narrow_control hm ⟨hr.1,hw⟩ hf)

end Family

end Sweep
end DelayedHopf
