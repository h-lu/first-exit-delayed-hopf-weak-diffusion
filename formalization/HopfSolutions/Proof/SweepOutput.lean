module

public import HopfSolutions.Proof.SweepSmall

/-! Complex mixed and forced coefficients with the original normalization powers. -/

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

def mixedValue (ξ : ℂ) :=
  mismatch η (Fast.projection a b η χ X (f₀.U ξ))
    (fastSolution a b η χ X ξ (f₀.U ξ) 0) .direct 0

def forcedValue (ξ : ℂ) :=
  (Fast.projection a b η χ X (f₀.U ξ) .direct 0 0 / (η:ℂ)^2 +
    Modulated.supply a X ξ .direct 0 / a.Λ) / (Real.rpow η (2/3):ℂ)

variable (h : Scales d₀ b D η)
include h

lemma bound (hc : 0 < χ₀) (hz : ‖ξ‖ < d₀.s) :
    ‖f₀.mixedValue ξ‖ ≤ Sweep.projectCost d₀ b + mixCost d₀ b D := by
  have he := h.env.small.1
  have hr := width_pos he
  have hi := f₀.project_error hz h.proj ⟨hr.le,width_eta h.env.small⟩ .direct
  have hu := f₀.mixed_error h hz .direct
  have hp := (constant_le hr.le _ _).trans hi
  have hq := (constant_le hr.le _ _).trans hu
  have hh := (norm_sub_le ..).trans (add_le_add hp hq)
  simp only [Fast.residual,Pi.sub_apply,sub_sub_sub_cancel_right] at hh
  rw [mixedValue,Fast.mismatch,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos he _).le,
    div_le_iff₀ (Real.rpow_pos_of_pos he _),add_mul]
  apply hh.trans
  apply add_le_add le_rfl
  have hC := Sweep.total_pos d₀ hc h.env.bound b
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [cube_split he]
  exact mul_le_of_le_one_left (Real.rpow_nonneg he.le _) (Real.rpow_le_one he.le h.env.small.2
    (by norm_num))

lemma fast_hol (ht : s ∈ Icc 0 (terminal η)) : Dependence.Hol (ball 0 d₀.s)
    (fun z => fastSolution a b η χ X z (f₀.U z) s) := by
  have hδ : DifferentiableOn ℂ (delta a η X) (ball 0 d₀.s) :=
    fun z hz => (f₀.board.analytic (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt
  exact Dependence.fast_solution (b₀ := Modulated.supply a X)
    (hδ.const_add (tip a b η χ X:ℂ))
    (fun i d z hz => (Modulated.supply_an h.env.valid ((mem_ball_zero_iff.mp hz).trans_le d₀.small)
      X i d).differentiableAt.differentiableWithinAt)
    isOpen_ball (width_pos h.env.small.1) f₀.proj_hol
    (fun z hz => f₀.small h (mem_ball_zero_iff.mp hz)) ht

lemma mixed_hol : AnalyticOnNhd ℂ f₀.mixedValue (ball 0 d₀.s) :=
  (((f₀.proj_hol .direct 0 0).sub
    (f₀.fast_hol h (left_mem_Icc.mpr (terminal_nn η)) .direct 0 0)).div_const _).analyticOnNhd
    isOpen_ball

omit h in
lemma forced_hol : AnalyticOnNhd ℂ f₀.forcedValue (ball 0 d₀.s) := by
  have hh : DifferentiableOn ℂ (fun z => Modulated.supply a X z .direct 0) (ball 0 d₀.s) :=
    fun z hz => (Modulated.supply_an d₀.margins.valid ((mem_ball_zero_iff.mp hz).trans_le d₀.small)
      X _ _).differentiableAt.differentiableWithinAt
  exact ((((f₀.proj_hol .direct 0 0).div_const _).add (hh.div_const _)).div_const _).analyticOnNhd
    isOpen_ball

end Family

end Sweep
end DelayedHopf
