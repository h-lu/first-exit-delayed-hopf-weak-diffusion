module

public import HopfSolutions.Proof.BranchCone

/-! A uniform bound for the exact logarithmic shift, retaining the dependence on r/η rather than on the full sweep time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Branch

open Hyperbolic Slit Carrier

variable {a : Data} {η χ χ₀ c B T b x P Q : ℝ} {z w v : ℂ} {i : Side} {u : State}

variable {X : Space} {A : Waves} {W : Space → Factors} {F G : Factors} {δ : ℝ}

open DiskFlow Taylor
variable {k K r R H s l : ℝ} {p q : ℂ} {α β' : ℂ → ℂ} {j : Channel}

open Passage
variable {R₀ θ A₀ D ε : ℝ} {f g : ℝ → ℂ} {t d : ℂ}


def shiftedD (a : Data) (η χ : ℝ) (w : ℂ) :=
  w + (η:ℂ)*gammaShift a χ*(Complex.log w - Real.log η)

lemma logRatio (h : Cone a r z) (he : 0 < η) (hr : η ≤ r) :
    ‖Complex.log z - Real.log η‖ ≤ 6*Real.sqrt (r/η) := by
  have hp : 1 ≤ r/η := (one_le_div he).mpr hr
  have hq : 1 ≤ Real.sqrt (r/η) := Real.one_le_sqrt.mpr hp
  have hh := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hq)
  rw [Real.log_sqrt (by linarith : 0 ≤ r/η)] at hh
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.log_re,h.norm,Complex.ofReal_re,
    ← Real.log_div h.pos.ne' he.ne',abs_of_nonneg (Real.log_nonneg hp),
    Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.log_im]
  linarith [Complex.abs_arg_le_pi z,Real.pi_lt_four]

lemma shift_eq (a : Data) (η χ : ℝ) (X : Space) (t : ℂ)
    (hs : shiftedGap a η χ X t ∈ Complex.slitPlane) :
    shiftedArg a η χ X t =
    Sector.time a (tx a η X) (shiftedD a η χ (shiftedGap a η χ X t)) := by
  rw [shiftedArg,one_div,Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hs),Sector.time,
    shiftedD,shiftedGap,shifted,L,one_div,Real.log_inv]
  push_cast
  ring

lemma sqrt_swap (he : 0 < η) (hr : 0 < r) :
    η * Real.sqrt (r/η) = r * Real.sqrt (η/r) := by
  rw [Real.sqrt_div hr.le,Real.sqrt_div he.le]
  have h₁ := Real.sqrt_pos.mpr hr
  have h₂ := Real.sqrt_pos.mpr he
  field_simp
  rw [Real.sq_sqrt he.le,Real.sq_sqrt hr.le]

lemma shift_size (h : Cone a r z) (he : 0 < η) (hr : η ≤ r) (hg : |gammaShift a χ| ≤ H)
    (hw : ‖w-z‖ ≤ a.p/8*r) :
    ‖shiftedD a η χ w - w‖ ≤ 8*H*Real.sqrt (η/r)*r := by
  have hp := h.pos
  have hH := (abs_nonneg _).trans hg
  have hd := h.log_diff hw
  have hu := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2/r)
  rw [show 2/r*(a.p/8*r)=a.p/4 by field_simp; ring] at hu
  have hs := Real.one_le_sqrt.mpr ((one_le_div he).mpr hr)
  have hl : ‖Complex.log w - Real.log η‖ ≤ 8*Real.sqrt (r/η) :=
    (norm_sub_le_norm_sub_add_norm_sub _ (Complex.log z) _).trans (by
      linarith [logRatio h he hr,h.valid.p_lt_one])
  rw [shiftedD,add_sub_cancel_left,norm_mul,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos he]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hg he.le) hl (norm_nonneg _) (by positivity)).trans_eq
  linear_combination 8*H * sqrt_swap he hp

lemma disk_shift (h : Cone a r z) (he : 0 < η) (hr : η ≤ r) (hg : |gammaShift a χ| ≤ H)
    (hf : Disk R (a.p/8*r) (fun x => f x-z)) :
    Disk R (8*H*Real.sqrt (η/r)*r) (fun x => shiftedD a η χ (f x)-f x) := by
  apply hf.shift (f := f) (φ := fun w => shiftedD a η χ w - w)
  intro w hw
  refine ⟨?_,shift_size h he hr hg hw⟩
  have hu := Geometry.log_analytic (h.safe hw).1
  unfold shiftedD
  fun_prop

end Branch
end DelayedHopf
