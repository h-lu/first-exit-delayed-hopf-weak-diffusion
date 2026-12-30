module

public import HopfSolutions.Proof.TaylorDisk

/-! Uniform convergence of spatial difference quotients on the real lift. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Taylor

open Growth

variable {r R h C B K x y : ℝ} {n d k m : ℕ} {t z w : ℂ}
variable {f g : ℝ → ℂ} {F G : ℂ → ℂ} {I : Set ℂ} {u v : ℂ → ℝ → ℂ}


lemma Disk.deriv_bound (hf : Disk r C f) (hr : 0 < r) :
    Disk (r/2) (C/(r/2)) (deriv f) := by
  obtain ⟨F,ha,he⟩ := hf
  refine ⟨deriv F,fun z hz => ⟨(ha z (by linarith)).1.deriv,?_⟩,?_⟩
  · simpa only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] using
      disk_estimate ha (half_pos hr) (z := z) (by linarith) 1
  intro x hx
  have hu : |x| < r := by linarith
  have ht := (ha (x:ℂ) (by simpa using hu.le)).1.differentiableAt.hasDerivAt.comp_ofReal
  exact (ht.congr_of_eventuallyEq (agree hu he)).deriv.symm

lemma Disk.diff (hf : Disk r C f) (hx : |x| < r) : DifferentiableAt ℝ f x :=
  (hf.analytic hx).differentiableAt

lemma Disk.lipschitz (hf : Disk r C f) (hr : 0 < r) (hx : |x| ≤ r/2) (hy : |y| ≤ r/2) :
    ‖f y-f x‖ ≤ C/(r/2)*|y-x| := by
  rw [← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun w hw => hf.diff ((abs_le.mpr hw).trans_lt (half_lt_self hr)))
    (fun _ hw => (hf.deriv_bound hr).real_le (abs_le.mpr hw))
    (convex_Icc (-(r/2)) (r/2)) (abs_le.mp hx) (abs_le.mp hy)

def quotient (f : ℝ → ℂ) (x h : ℝ) := (h:ℂ)⁻¹ * (f (x+h)-f x)

lemma Disk.difference (hf : Disk r C f) (hr : 0 < r) (hx : |x| ≤ r/8) (hh : |h| ≤ r/8) :
    ‖f (x+h)-f x - (h:ℂ)*deriv f x‖ ≤ (C/(r/2)/(r/2/2)) * |h| * |h| := by
  let g (t : ℝ) := f (x+t)-f x - (t:ℂ)*deriv f x
  have hD (t : ℝ) (ht : t ∈ Icc (-|h|) |h|) :
      HasDerivAt g (deriv f (x+t) - deriv f x) t := by
    have hp : |x+t| < r := (abs_add_le ..).trans_lt (by linarith [abs_le.mpr ht])
    have hu := (hf.diff hp).hasDerivAt.scomp t ((hasDerivAt_id' t).const_add x)
    have hD := (hu.sub_const (f x)).sub ((hasDerivAt_id' t).ofReal_comp.mul_const (deriv f x))
    simp only [Complex.ofReal_one,one_mul,one_smul] at hD
    exact hD
  have he (t : ℝ) (ht : t ∈ Icc (-|h|) |h|) : ‖deriv g t‖ ≤ C/(r/2)/(r/2/2)*|h| := by
    rw [(hD t ht).deriv]
    have hp : |x+t| ≤ r/2/2 := (abs_add_le ..).trans (by linarith [abs_le.mpr ht])
    have hb := (hf.deriv_bound hr).lipschitz (half_pos hr) (x := x) (by linarith) hp
    rw [add_sub_cancel_left] at hb
    have hC : 0 ≤ C := (norm_nonneg _).trans (hf.real_le (x := x) (by linarith))
    exact hb.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity))
  have ht := Convex.norm_image_sub_le_of_norm_deriv_le (fun t h => (hD t h).differentiableAt)
    he (convex_Icc ..) (show (0:ℝ) ∈ Icc (-|h|) |h| from ⟨by simp,abs_nonneg _⟩)
    (abs_le.mp (le_refl |h|))
  simpa [g] using ht

lemma Disk.slope (hf : Disk r C f) (hr : 0 < r) (hx : |x| ≤ r/8)
    (hh : |h| ≤ r/8) (hn : h ≠ 0) :
    dist (deriv f x) (quotient f x h) ≤ (C/(r/2)/(r/2/2))*|h| := by
  rw [dist_comm,dist_eq_norm,quotient,← inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hn)
    (deriv f x),← mul_sub,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    inv_mul_le_iff₀ (abs_pos.mpr hn),mul_comm |h|]
  exact hf.difference hr hx hh

end Taylor
end DelayedHopf
