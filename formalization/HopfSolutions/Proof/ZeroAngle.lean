module

public import HopfSolutions.Proof.ZeroAllowance

/-! Control of the angular contribution on the slit, including changes of sign of the phase. -/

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

def angle (z : ℂ) := (Complex.log z).im
def turn (c z : ℂ) := -(c/z).im

lemma turn_nonneg (ha : 0 ≤ (a.Λ*z).re) : 0 ≤ turn (velocity a .direct 0) z := by
  simp [Data.Λ] at ha
  simp only [turn,velocity,ite_true,Channel.coeff,id_eq,Complex.div_im,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  rw [← sub_div]
  apply neg_nonneg.mpr
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)

lemma angle_D (hd : HasDerivAt Z (-c) s) (hs : Z s ∈ Complex.slitPlane) :
    HasDerivAt (fun y => angle (Z y)) (turn c (Z s)) s := by
  have ht := (Complex.hasDerivAt_log hs).scomp s hd
  have hu : HasDerivAt (fun y => Complex.log (Z y)) (-(c/Z s)) s := by
    simpa [Function.comp_def,div_eq_mul_inv] using ht
  rw [turn,← Complex.neg_im]
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hu

lemma real_rate (χ : ℝ) (c z : ℂ) :
    (c * principal χ z).re = 2/3*speed c z/‖z‖ + (2/3*χ)*turn c z := by
  have he : c * principal χ z = (c/z) * ((2/3:ℂ)*beta χ) := by unfold principal; ring
  rw [he]
  norm_num [Complex.mul_re,Complex.mul_im,beta,turn,speed_div]
  ring

def clock (K χ₀ η : ℝ) (c z : ℂ) :=
  K * potential η c z + χ₀ * angle z

lemma clock_abs (hr : Range η ‖z‖) (hc : ‖c‖ ≤ 2) (hk : 0 ≤ K) (hχ : 0 ≤ χ₀) :
    |clock K χ₀ η c z| ≤ K*18+χ₀*4 := by
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hk,abs_of_nonneg hχ,angle,Complex.log_im]
  exact add_le_add (mul_le_mul_of_nonneg_left (bounded hc hr) hk)
    (mul_le_mul_of_nonneg_left ((Complex.abs_arg_le_pi _).trans Real.pi_lt_four.le) hχ)

lemma clock_D (hd : HasDerivAt Z (-c) s) (hc : 1 ≤ ‖c‖)
    (hs : Z s ∈ Complex.slitPlane) (hr : Range η ‖Z s‖) (hk : 0 ≤ K)
    (hχ : |χ| ≤ χ₀) (ht : 0 ≤ turn c (Z s)) :
    ∃ A, HasDerivAt (fun y => clock K χ₀ η c (Z y)) A s ∧ 0 ≤ A ∧
      (c*principal χ (Z s)).re + K*(sumWeight η ‖Z s‖/‖Z s‖) -
        2/3*speed c (Z s)/‖Z s‖ ≤ A := by
  obtain ⟨d,hd',hh⟩ := potential_D hd hc hr
  have hu := (div_le_div_of_nonneg_right (le_add_of_nonneg_right (bend_nn c (Z s))) hr.rp.le).trans hh
  have hv := (div_nonneg (basic hr).1.1 hr.rp.le).trans hu
  have hx := (abs_nonneg _).trans hχ
  refine ⟨_,(hd'.const_mul K).add ((angle_D hd hs).const_mul χ₀),by positivity,?_⟩
  rw [real_rate]
  linarith only [mul_le_mul_of_nonneg_left hu hk,mul_le_mul_of_nonneg_right
    (show 2/3*χ ≤ χ₀ by linarith [(le_abs_self χ).trans hχ]) ht]

end Scalar

end ZeroMode
end DelayedHopf
