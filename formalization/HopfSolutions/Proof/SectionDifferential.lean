module

public import HopfSolutions.Proof.RangeEntrance

/-! Exact differential equation of the incident solution at complex time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Section

open Contour Cells Late

variable {a : Data} {η B e χ h x Y w r K : ℝ} {F u : Trace} {t z : ℂ} {S : Set ℂ}

lemma primitive_D {p : ℂ} {f : ℂ → ℂ} (hf : Approximable S f) (hs : Convex ℝ S)
    (hp : p ∈ S) (hz : S ∈ 𝓝 z) :
    HasDerivAt (Contour.primitive p f) (f z) z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hz ((hf.continuousOn.continuousAt hz).preimage_mem_nhds (Metric.ball_mem_nhds _ he)))
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with w hw
  have hw' : ‖w‖ < r := by simpa using hw
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : walk (z+w) w t ∈ Metric.ball z r := by
    rw [Metric.mem_ball,dist_eq_norm,walk,show z+w-(t:ℂ)*w-z = ((1-t:ℝ):ℂ)*w by push_cast; ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans_lt hw'
  have ht := piece_primitive hf hs hp zero_le_one (fun t ht => (hh (hm t ht)).1)
  rw [show walk (z+w) w 1 = z by simp [walk]] at ht
  have hg : piece (z+w) w 1 (fun _ => f z) = w*f z := by simp [piece]
  rw [← ht,smul_eq_mul,← hg,mul_comm]
  apply (piece_error zero_le_one (S := Metric.ball z r)
    (hf.continuousOn.mono (fun _ hy => (hh hy).1)) continuousOn_const hm ?_).trans_eq (mul_one _)
  intro y hy
  simpa only [← dist_eq_norm] using (Metric.mem_ball.mp (hh hy).2).le

lemma quad_D (a : Data) (η : ℝ) (j : ℤ) (z : ℂ) :
    HasDerivAt (Initial.quad a η j) ((z-zeta a η j)/(eps η:ℂ)) z := by
  have hd := (((hasDerivAt_id' z).sub_const (zeta a η j)).div_const ((η:ℂ)^2))
  convert (hd.pow 2).div_const 2 using 1
  · rfl
  simp only [eps,Complex.ofReal_pow,Nat.cast_ofNat]
  ring

lemma exact_D (a : Data) (η : ℝ) (j : ℤ) (z : ℂ) :
    HasDerivAt (fun t => Initial.exactMode a η t j)
      (((z-zeta a η j)/(eps η:ℂ))*Initial.exactMode a η z j+(fhat a j:ℂ)/(η:ℂ)^2) z := by
  have hd := (((hasDerivAt_id' z).sub_const (zeta a η j)).div_const ((η:ℂ)^2))
  have h₁ := (Initial.half_deriv (-Initial.arg a η j z)).comp z hd.neg
  have h₂ := (((quad_D a η j z).sub_const (Initial.quad a η j (-a.T))).cexp).mul_const
    (Initial.half (-Initial.start a η j))
  convert (h₁.sub h₂).const_mul (fhat a j:ℂ) using 1
  · rfl
  simp only [Initial.exactMode,Initial.past,Initial.arg,eps,
    Complex.ofReal_pow]
  ring

end Section
end DelayedHopf
