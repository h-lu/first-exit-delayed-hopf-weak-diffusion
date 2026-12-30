module

public import HopfSolutions.Proof.ZeroTip

/-! The power two thirds and an inverse cube root scale. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ZeroMode

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

namespace Scalar
open Radial
variable {D : ℝ} {Z : ℝ → ℂ} {l : ℝ → ℝ}

def power (r : ℝ) := r ^ (2/3:ℝ)
def scale3 (r : ℝ) := power r/r

lemma power_pos (hr : 0 < r) : 0 < power r := Real.rpow_pos_of_pos hr _
lemma power_cap (hr : Range η r) : power r ≤ 1 := Real.rpow_le_one hr.rp.le hr.cap (by norm_num)
lemma scale_pos (hr : 0 < r) : 0 < scale3 r := div_pos (power_pos hr) hr
lemma scale_alt (hr : 0 < r) : scale3 r = r ^ (-(1/3):ℝ) := by
  rw [show -(1/3:ℝ) = 2/3-1 by norm_num,Real.rpow_sub_one hr.ne',scale3,power]

lemma scale_anti (hd : 0 < δ) (hr : δ ≤ r) : scale3 r ≤ scale3 δ := by
  rw [scale_alt hd,scale_alt (hd.trans_le hr),Real.rpow_neg hd.le,Real.rpow_neg (hd.trans_le hr).le]
  simpa only [one_div] using one_div_le_one_div_of_le
    (Real.rpow_pos_of_pos hd (1/3:ℝ)) (Real.rpow_le_rpow hd.le hr (by norm_num))

lemma scale_ge (hd : 0 < δ) (he : δ ≤ 1) : 1 ≤ scale3 δ := by
  have hv := scale_anti hd he
  simpa [scale3,power] using hv

lemma scale_power (hr : 0 < r) : scale3 r*r = power r := div_mul_cancel₀ _ hr.ne'

lemma power_D (hd : HasDerivAt Z (-c) s) (hr : 0 < ‖Z s‖) :
    HasDerivAt (fun y => power ‖Z y‖)
      (-(2/3)*speed c (Z s)/‖Z s‖ * power ‖Z s‖) s := by
  convert (norm_D hd hr).rpow_const (p := 2/3) (Or.inl hr.ne') using 1
  · rfl
  rw [Real.rpow_sub_one hr.ne',power]
  ring

lemma scale_D (hd : HasDerivAt Z (-c) s) (hr : 0 < ‖Z s‖) :
    HasDerivAt (fun y => scale3 ‖Z y‖)
      (speed c (Z s) * power ‖Z s‖ / (3*‖Z s‖^2)) s := by
  convert (power_D hd hr).fun_div (norm_D hd hr) hr.ne' using 1
  · rfl
  field_simp
  ring
end Scalar

end ZeroMode
end DelayedHopf
