module

public import HopfSolutions.Proof.PoleCone

/-! A common closed sector, with room for small relative perturbations of the gap. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Passage

variable {a : Data} {b : Setup} {B η χ χ₀ x y s r : ℝ} {F : Frame} {X : Space} {z v : ℂ}

def inside (a : Data) (z : ℂ) := -(a.p/2)*‖z‖ ≤ (a.Λ*z).re

lemma inside_slit (ha : a.Valid) (hz : z ≠ 0) (hu : inside a z) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hw : z.im = 0
  · left
    by_contra! hh
    have hn : ‖z‖ ≤ -z.re := by
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      rw [hw,abs_zero,add_zero,abs_of_nonpos hh]
    rw [inside,projected,hw,add_zero] at hu
    nlinarith [mul_pos ha.p_pos (norm_pos_iff.mpr hz),mul_le_mul_of_nonneg_left hn ha.p_pos.le]
  exact Or.inr hw

lemma cone_angle (ha : a.Valid) :
    ∃ θ ∈ Ioo (0:ℝ) π, ∀ z : ℂ, z ≠ 0 → inside a z → |z.arg| ≤ π-θ := by
  let S := Metric.sphere (0:ℂ) 1 ∩ {z | inside a z}
  have hc : IsCompact S := by
    apply (isCompact_sphere _ _).inter_right
    unfold inside
    exact isClosed_le (by fun_prop) (by fun_prop)
  have h1 : (1:ℂ) ∈ S := by
    refine ⟨by simp,?_⟩
    rw [mem_ofPred_eq,inside,projected,Complex.one_re,Complex.one_im,norm_one]
    linarith [ha.p_pos]
  have hm (z : ℂ) (h : z ∈ S) : z ∈ Complex.slitPlane :=
    inside_slit ha (by have : ‖z‖ = 1 := by simpa using h.1
                       exact norm_pos_iff.mp (this.symm ▸ zero_lt_one)) h.2
  obtain ⟨w,hw,hx⟩ := hc.exists_isMaxOn ⟨1,h1⟩
    (show ContinuousOn (fun z : ℂ => |z.arg|) S from fun z h =>
      (Complex.continuousAt_arg (hm z h)).abs.continuousWithinAt)
  have hw' := (Complex.mem_slitPlane_iff_arg.mp (hm w hw)).1
  have ht : |w.arg| < π :=
    abs_lt.mpr ⟨Complex.neg_pi_lt_arg _,lt_of_le_of_ne (Complex.arg_le_pi _) hw'⟩
  refine ⟨(π-|w.arg|)/2,⟨by linarith,by linarith [Real.pi_pos,abs_nonneg w.arg]⟩,?_⟩
  intro z hz hu
  have hp := inv_pos.mpr (norm_pos_iff.mpr hz)
  have hn : ((‖z‖⁻¹:ℝ):ℂ)*z ∈ S := by
    refine ⟨?_,?_⟩
    · simp [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    rw [mem_ofPred_eq]
    unfold inside at hu ⊢
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_left_comm a.Λ,
        Complex.re_ofReal_mul]
    linarith [mul_le_mul_of_nonneg_left hu hp.le]
  have h := hx hn
  dsimp at h
  rw [Complex.arg_real_mul z hp] at h
  linarith

lemma perturbed (ha : a.Valid) (hz : 0 < ‖z‖) (hc : 0 ≤ (a.Λ*z).re)
    (hv : ‖v-z‖ ≤ a.p / 8 * ‖z‖) : v ≠ 0 ∧ inside a v := by
  have hn := norm_le_norm_sub_add z v
  rw [norm_sub_rev] at hn
  have hw : ‖z‖/2 ≤ ‖v‖ := by nlinarith [ha.p_lt_one]
  have hs := projected_bound ha (z-v)
  rw [mul_sub,Complex.sub_re,norm_sub_rev] at hs
  exact ⟨norm_pos_iff.mp ((half_pos hz).trans_le hw),by
    unfold inside
    linarith [mul_le_mul_of_nonneg_left hw ha.p_pos.le]⟩

end Passage
end DelayedHopf
