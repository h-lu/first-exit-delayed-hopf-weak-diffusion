module

public import HopfSolutions.Proof.SendCorrection

/-! A uniform integrable estimate for the error of the corrected mode. -/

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

def level0 (a : Data) (Y : Inner) (B : ℝ) :=
  B + ‖Y.input a .direct‖ + ‖Y.input a .reflected‖
def charge (a : Data) (Y : Inner) (B : ℝ) :=
  3*tripleCost B (level0 a Y B) + ‖bias a Y‖

lemma charge_pos (a : Data) (Y : Inner) (hb : 0 < B) : 0 < charge a Y B := by
  unfold charge tripleCost level0 pairCost
  positivity

lemma Shape.rest (h : Shape a Y B z) :
    ‖rest0 a Y z‖ ≤ charge a Y B * (1+Real.log ‖z‖)/‖z‖^2 := by
  have hu := h.large
  have hl := Real.log_nonneg hu
  have hb := h.pos
  have ht := zero_lt_one.trans_le hu
  have hh : ‖Y.H z 0‖ ≤ level0 a Y B := by
    apply (norm_le_norm_sub_add _ (Y.input a .direct)).trans
    exact (add_le_add_left (h.central.trans (div_le_self hb.le
      (Real.one_le_rpow hu (by norm_num)))) _).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  have hk : ‖Y.input a .reflected‖ ≤ level0 a Y B := le_add_of_nonneg_left (by positivity)
  have h₁ := triple_error hb hu h.oddA h.oddC h.evenH hh
  have h₂ := triple_error hb hu h.oddA h.oddA h.evenK hk
  have h₃ : ‖bias a Y/(3*z^2)‖ ≤ ‖bias a Y‖ * (1+Real.log ‖z‖)/‖z‖^2 := by
    rw [norm_div,norm_mul,Complex.norm_ofNat,norm_pow]
    gcongr
    · exact le_mul_of_one_le_right (norm_nonneg _) (by linarith)
    · nlinarith [sq_nonneg ‖z‖]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) h₃).trans
  rw [norm_mul,Complex.norm_ofNat]
  apply (add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)) h₂) _).trans
  unfold charge
  exact le_of_eq (by ring)

lemma gauge_norm (z : ℂ) : ‖gauge z‖ = Real.exp z.re * ‖z‖^(2/3:ℝ) := by
  rw [gauge,norm_mul,Complex.norm_exp, show (2/3:ℂ) = ((2/3:ℝ):ℂ) by norm_num,
    Complex.norm_cpow_real]

lemma Shape.rate (h : Shape a Y B z) :
    ‖-(gauge z * rest0 a Y z)‖ ≤
      Real.exp z.re*charge a Y B*(1+Real.log ‖z‖)/‖z‖^(4/3:ℝ) := by
  have ht := zero_lt_one.trans_le h.large
  rw [norm_neg,norm_mul,gauge_norm]
  apply (mul_le_mul_of_nonneg_left h.rest (by positivity :
    0 ≤ Real.exp z.re * ‖z‖^(2/3:ℝ))).trans_eq
  rw [show ‖z‖^2 = ‖z‖^(2/3+4/3:ℝ) by norm_num,
    Real.rpow_add ht]
  field_simp

end Emission
end DelayedHopf
