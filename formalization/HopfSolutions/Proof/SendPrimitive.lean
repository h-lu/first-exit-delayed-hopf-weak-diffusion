module

public import HopfSolutions.Proof.SendRate

/-! A real majorant with exactly the logarithmic tail required on a vertical line. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample} {ζ : ι → ℂ} {q : Bool}

def density (x : ℝ) := (1+Real.log x)/x^(4/3:ℝ)
def primitive (x : ℝ) := 3*(4+Real.log x)/x^(1/3:ℝ)

lemma primitive_D (hx : 0 < x) :
    HasDerivAt primitive (-density x) x := by
  have hp := Real.rpow_pos_of_pos hx (1/3:ℝ)
  have hd := (((Real.hasDerivAt_log hx.ne').const_add 4).const_mul 3).div
    (Real.hasDerivAt_rpow_const (p := 1/3) (Or.inl hx.ne')) hp.ne'
  unfold primitive density
  convert hd using 1
  rw [show (4/3:ℝ) = 1/3+1 by norm_num,Real.rpow_add_one hx.ne',Real.rpow_sub_one hx.ne']
  field_simp
  ring

lemma tendsto_log_part (hr : 0 < r) (M : ℝ) :
    Tendsto (fun x : ℝ => (M+Real.log x)/x^r) atTop (𝓝 0) := by
  simpa only [add_div,zero_add] using
    (tendsto_const_nhds (x := M) |>.div_atTop (tendsto_rpow_atTop hr)).add
      (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero

lemma primitive_limit : Tendsto primitive atTop (𝓝 0) := by
  unfold primitive
  simpa only [← mul_div_assoc,mul_zero] using
    (tendsto_log_part (by norm_num : (0:ℝ)<1/3) 4).const_mul 3

lemma density_limit : Tendsto density atTop (𝓝 0) :=
  tendsto_log_part (by norm_num : (0:ℝ)<4/3) 1

lemma primitive_le (hx : 1 ≤ x) :
    primitive x ≤ 12 * (1+Real.log x) / x^(1/3:ℝ) :=
  div_le_div_of_nonneg_right (by linarith [Real.log_nonneg hx])
    (Real.rpow_nonneg (by linarith) _)

lemma primitive_nonneg (hx : 1 ≤ x) : 0 ≤ primitive x := by
  have ht := zero_lt_one.trans_le hx
  have hu := Real.log_nonneg hx
  unfold primitive
  positivity

lemma density_anti (hx : 1 ≤ x) (hy : x ≤ y) : density y ≤ density x := by
  have hp := zero_lt_one.trans_le hx
  have hq := hp.trans_le hy
  have hl := Real.log_nonneg hx
  have hm : 1+Real.log y ≤ (1+Real.log x)*(y/x) := by
    have hj := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at hj
    nlinarith [one_le_div hp |>.mpr hy]
  have he := Real.rpow_le_rpow hp.le hy (by norm_num : (0:ℝ) ≤ 1/3)
  unfold density
  rw [show (4/3:ℝ) = 1/3+1 by norm_num,Real.rpow_add_one hp.ne',Real.rpow_add_one hq.ne']
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ y^(1/3:ℝ)*y)).trans
  rw [show (1+Real.log x)*(y/x)/(y^(1/3:ℝ)*y) =
    (1+Real.log x)/(y^(1/3:ℝ)*x) by field_simp]
  gcongr

end Emission
end DelayedHopf
