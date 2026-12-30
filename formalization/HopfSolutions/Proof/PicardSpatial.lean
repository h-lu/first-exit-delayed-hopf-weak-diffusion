module

public import HopfSolutions.Proof.PicardDuhamel

/-! Holomorphy of the time convolution on the open displacement disk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Picard

open Metric Persist
variable {a : Data} {η χ s t r R x y v δ A B C D H K M P : ℝ}
variable {X : Space} {f g : ℂ → ℂ} {u : Trajectory} {z w : ℂ} {n m : ℕ}

variable {d : Frame} {l : Filter Frame} {F G U W V : Family}
variable {k b : ℝ} {κ : Frame → ℝ} {φ ψ : ℝ → ℂ}

lemma kernel_integrable (k : ℝ) (hf : ContinuousOn φ (Icc 0 b)) (ht : t ∈ Icc 0 b) :
    IntervalIntegrable (fun s => kernel k t s*φ s) volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht.1]
  exact (kernel_cont k t).continuousOn.mul (hf.mono (Icc_subset_Icc_right ht.2))

lemma regular_convolution (hf : RegularAt d r (F d)) (hb : Controlled d r B (F d))
    (hk : 0 ≤ κ d) :
    RegularAt d r (convolve κ F d) := by
  constructor
  · intro t ht
    let g : ℂ → ℝ → ℂ := fun z s => kernel (κ d) t s * F d s z
    have h₁ : ∀ z ∈ patch d r, Integrable (g z) (volume.restrict (Ioc 0 t)) := fun _ hz =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
        (kernel_integrable _ (hf.time _ hz) ht)
    have h₂ : ∀ᵐ s ∂volume.restrict (Ioc 0 t), DifferentiableOn ℂ (fun w => g w s) (patch d r) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs w hw
      have hs' : s ∈ (life d.η) := ⟨hs.1.le,hs.2.trans ht.2⟩
      exact (hf.space _ hs' _ hw).differentiableAt.differentiableWithinAt.const_mul _
    have h₃ : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ w ∈ patch d r, ‖g w s‖ ≤ B := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs w hw
      dsimp only [g]
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (kernel_le hk hs.2)).trans
        (hb s ⟨hs.1.le,hs.2.trans ht.2⟩ w hw)
    have h₄ := Arc.diff_average isOpen_ball h₁ (integrable_const B) h₂ h₃
    have e : convolve κ F d t = fun z => ∫ s in Ioc 0 t, g z s := by
      funext z
      exact intervalIntegral.integral_of_le ht.1
    rw [e]
    exact h₄.analyticOnNhd isOpen_ball
  intro z hz t ht
  exact (duhamel_deriv _ (hf.time _ hz) ht).continuousWithinAt

end Picard
end DelayedHopf
