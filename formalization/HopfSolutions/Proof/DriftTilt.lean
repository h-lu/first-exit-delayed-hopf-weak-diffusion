module

public import HopfSolutions.Proof.DriftClose

/-! The exponential gauge preserves both the equation and the origin bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Drift

open Bromwich
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x y v t s r α ν B C D L K : ℝ} {w b c z : ℂ} {n : ℤ}
variable {P Q R S : Spectrum} {f g : ℝ → ℂ} {F G : ℝ → E}

open Arc

lemma tilt_cont (hp : ContinuousOn P (Icc 0 1)) (z : ℂ) : ContinuousOn (tilt z P) (Icc 0 1) :=
  (show ContinuousOn (fun x : ℝ => Complex.exp (z*x)) (Icc 0 1) by clear hp; fun_prop).smul hp

lemma tilt_zero (z : ℂ) (P : Spectrum) : tilt z P 0 = P 0 := by simp [tilt]

lemma tilt_close (h : Weak w P Q) (z : ℂ) : Close (tilt z P) := by
  obtain ⟨B,hB,h₁⟩ := h.near
  obtain ⟨C,hC,h₂⟩ := tilt_leading h z
  refine ⟨C+‖z‖*2+B,by positivity,?_⟩
  filter_upwards [small,h₁,h₂] with x hx hu hv
  have hi := Ioo_subset_Icc_self hx
  have hm : ‖(z*x) • e‖ ≤ ‖z‖*baseRate x*2 := by
    rw [norm_smul,e_norm,norm_mul,Complex.norm_real,Real.norm_of_nonneg hi.1]
    gcongr
    exact le_rate hi
  have ht := hv.trans (mul_le_mul_of_nonneg_left (pow_le_rate hi) hC)
  linarith only [norm_sub_le_norm_sub_add_norm_sub (tilt z P x) (P x) e,
    norm_sub_norm_le (tilt z P x-P x) ((z*x) • e),hm,ht,hu]

lemma tilt_tri (z : ℂ) (P Q R : Spectrum) (x : ℝ) :
    average3 (tilt z P) (tilt z Q) (tilt z R) x =
      Complex.exp (z*x) • average3 P Q R x := by
  rw [average3,average3,← integral_smul]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  simp only [tri,tilt,map_smul,_root_.smul_apply,smul_smul,
    ← Complex.exp_add,part]
  push_cast
  ring_nf

lemma tilt_pair (z : ℂ) (P Q : Spectrum) (x : ℝ) :
    average2 (tilt z P) (tilt z Q) x = Complex.exp (z*x) • average2 P Q x := by
  rw [average2,average2,← integral_smul]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  simp only [pair,tilt,map_smul,_root_.smul_apply,smul_smul,
    ← Complex.exp_add]
  push_cast
  ring_nf

lemma tilt_weak (h : Weak w P Q) (z : ℂ) : Weak w (tilt z P) (tilt z Q) := by
  refine ⟨h.unit,tilt_cont h.cont z,tilt_cont h.second z,?_,
    (tilt_zero z P).trans h.zero,tilt_close h z,?_⟩
  · intro x hx n hn
    rw [tilt,Arc.smul_apply,h.parity x hx n hn,mul_zero]
  intro x hx n hn
  rw [tilt_tri,Arc.smul_apply,tilt,Arc.smul_apply,h.eqn x hx n hn]
  ring

lemma distance (h : Leading P R z) (hr : Weak w R S) :
    Err (fun x => P x - tilt z R x) := by
  refine (Err.sub h (tilt_leading hr z)).congr ?_
  exact Eventually.of_forall fun _ => by abel

end Drift
end DelayedHopf
