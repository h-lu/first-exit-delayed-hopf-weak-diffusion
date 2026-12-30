module

public import HopfSolutions.Proof.SectionTail

/-! Uniform first and second derivative estimates at the complex wall. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Section

open Contour Cells Late

variable {a : Data} {η B e χ h x Y w r K : ℝ} {F u : Trace} {t z : ℂ} {S : Set ℂ}
open Tracks Passage DiskFlow Metric
variable {m d : ℕ} {i : Channel} {n : ℤ} {A : Waves} {U : Pair}
  {v : Trajectory} {X : Space} {y M : ℝ}

variable {f : ℂ → ℂ} {s : ℝ}

lemma within_strip (_hw : 0 < w) (hz : z ∈ strip x Y (w/2)) :
    closedBall z (w/2) ⊆ strip x Y w := by
  intro t ht
  rw [mem_closedBall,dist_eq_norm] at ht
  have hr := (Complex.abs_re_le_norm (t-z)).trans ht
  have hi := (Complex.abs_im_le_norm (t-z)).trans ht
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  exact ⟨by rw [← sub_add_sub_cancel t.re z.re x]; linarith [hz.1,abs_add_le (t.re-z.re) (z.re-x)],
    by linarith [hz.2,abs_add_le (t.im-z.im) z.im,show |t.im-z.im+z.im| = |t.im| by simp]⟩

lemma cauchy (hf : AnalyticOnNhd ℂ f (strip x Y w))
    (hb : ∀ z ∈ strip x Y w, ‖f z‖ ≤ M)
    (hw : 0 < w) (hz : z ∈ strip x Y (w/2)) :
    ‖deriv f z‖ ≤ M/(w/2) :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hw)
    ((hf.differentiableOn.mono (closure_ball_subset_closedBall.trans
      (within_strip hw hz))).diffContOnCl)
    (fun _ ht => hb _ (within_strip hw hz (sphere_subset_closedBall ht)))

lemma difference_bound {p : ℂ} (hc : Convex ℝ S) (hf : AnalyticOnNhd ℂ f S)
    (hs : ∀ z ∈ S, ‖deriv f z‖ ≤ M) (hz : z ∈ S) (hp : p ∈ S) :
    ‖f p-f z‖ ≤ M*‖p-z‖ :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ ht => (hf _ ht).differentiableAt.hasDerivAt.hasDerivWithinAt) hs hc hz hp

lemma diff2_bound {p : ℂ} (hc : Convex ℝ S) (hf : AnalyticOnNhd ℂ f S)
    (hM : 0 ≤ M) (hs : ∀ z ∈ S, ‖deriv (deriv f) z‖ ≤ M) (hz : z ∈ S) (hp : p ∈ S) :
    ‖f p-f z-(p-z)*deriv f z‖ ≤ M*‖p-z‖^2 := by
  let g (u : ℂ) := f u - u*deriv f z
  have hd (t : ℂ) (ht : t ∈ S) : HasDerivAt g (deriv f t-deriv f z) t := by
    simpa [g] using! (hf t ht).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' t).mul_const (deriv f z))
  have h₁ : z ∈ S ∩ closedBall z ‖p-z‖ := ⟨hz,mem_closedBall_self (norm_nonneg _)⟩
  have h₂ : p ∈ S ∩ closedBall z ‖p-z‖ := ⟨hp,by rw [mem_closedBall,dist_eq_norm]⟩
  rw [show f p-f z-(p-z)*deriv f z = g p-g z by unfold g; ring,sq,← mul_assoc]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := S ∩ closedBall z ‖p-z‖) (fun t ht => (hd t ht.1).hasDerivWithinAt)
    (fun t ht => (difference_bound hc hf.deriv hs hz ht.1).trans
      (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_eq_norm] using ht.2) hM))
    (hc.inter (convex_closedBall ..)) h₁ h₂

structure DataAt (a : Data) (x y : ℝ) (G H : ℂ → Jet) : Prop where
  good : Good (wall a x y) G
  decay : Smooth (wall a x y) G
  var : Good (wall a x y) H
  vertical : ∃ D, Vertical (wall a x y) G H D

end Section
end DelayedHopf
