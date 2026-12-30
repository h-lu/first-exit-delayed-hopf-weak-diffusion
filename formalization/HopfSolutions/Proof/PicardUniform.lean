module

public import HopfSolutions.Proof.PicardGradient

/-! Choosing a single bound for the field, its derivatives, the intensity and both errors. -/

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

lemma Size.uniform (h : Size l r n F) (hr : R ≤ r) :
    ∀ᶠ B in atTop, ∀ᶠ d in l, Controlled d R (B*scale d n) (F d) := by
  obtain ⟨C,_,hc⟩ := h
  filter_upwards [eventually_ge_atTop C] with B hB
  filter_upwards [hc] with d hd t ht z hz
  exact (hd t ht z (patch_mono hr hz)).trans (mul_le_mul_of_nonneg_right hB (scale_pos d n).le)

structure Accuracy (a : Data) (F : Family) (d : Frame) (B : ℝ) : Prop where
  solution : Controlled d (1/2) (B*scale d 0) (field a F d)
  rate : Controlled d (1/2) (B*scale d 0) (rateField a F d)
  gradient : Controlled d (1/2) (B*scale d 2) (dz (field a F) d)
  shift : Controlled d (1/2) (B*scale d 4) ((field a F-background a) d)
  square : Controlled d (1/2) (B*scale d 12) (squareError a F d)
  speed : Controlled d (1/2) (B*scale d 12) ((velocity a F*field a F) d)
  residual : Controlled d (1/2) (B*scale d 128) (((F-load a (solve a F))*field a F) d)

lemma Approximation.uniform (h : Approximation a l F) (q : Regime a l) :
    ∀ᶠ B in atTop, ∀ᶠ d in l, Accuracy a F d B := by
  have hr : (1:ℝ)/2 ≤ 3/4 := by norm_num
  have hu := h.form q
  filter_upwards [(h.field_size q).uniform hr,(h.speed_size q).uniform hr,
    (hu.gradient q (by norm_num) (by norm_num : (1:ℝ)/2 < 3/4)).uniform le_rfl,
    (hu.wave_change q (by norm_num)).uniform hr,(h.square_size q).uniform hr,
    (h.slow_size q).uniform hr,(h.field_error q).uniform le_rfl] with B h₁ h₂ h₃ h₄ h₅ h₆ h₇
  filter_upwards [h₁,h₂,h₃,h₄,h₅,h₆,h₇] with d ha hb hc hd he hf hg
  exact ⟨ha,hb,hc,hd,he,hf,hg⟩

end Picard
end DelayedHopf
