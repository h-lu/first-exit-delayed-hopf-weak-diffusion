module

public import HopfSolutions.Proof.PicardReciprocal

/-! Extra spatial accuracy from the nearly constant initial phase on each patch. -/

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

lemma Form.variation (h : Form l r U) (q : Regime a l) (hr : r ≤ 1) :
    Size l r 2 (wave a U-frozen a) := by
  have hh := ((h.wave_change q hr).weaken (by decide : 2 ≤ 4)).add
    ((background_variation q).narrow hr)
  rwa [sub_add_sub_cancel] at hh

lemma frozen_regular (a l r) : Regular l r (frozen a) :=
  (rotation_regular ..).mul (center_regular ..)

lemma frozen_size (q : Regime a l) : Size l 1 0 (frozen a) := by
  have h := (background_size q).sub (background_variation q).bounded
  rwa [sub_sub_cancel] at h

lemma dz_frozen (a : Data) : dz (frozen a) = 0 := by
  funext d t z
  change ((Persist.radius d.η):ℂ)*deriv (fun _ : ℂ => turn d.χ (plateau a d.η) t*d.f 0) z = 0
  rw [deriv_const,mul_zero]

lemma second_frozen (a : Data) : second (frozen a) = 0 := by
  rw [second,dz_frozen]
  funext d t z
  simp [dz]

lemma Form.gradient (h : Form l r U) (q : Regime a l) (hr : r ≤ 1) (hs : R < r) :
    Size l R 2 (dz (wave a U)) := by
  have h₁ := (h.variation q hr).dz_sub (h.wave_reg q) (frozen_regular ..) hs
  rwa [dz_frozen,sub_zero] at h₁

lemma Form.second (h : Form l r U) (q : Regime a l) (hr : r ≤ 1) (hs : R < r) :
    Size l R 2 (Picard.second (wave a U)) := by
  have h₁ := (h.variation q hr).second_sub (h.wave_reg q) (frozen_regular ..)
    (h.wave_size q hr) ((frozen_size q).narrow hr) hs
  rwa [second_frozen,sub_zero] at h₁

lemma Form.diffusion (h : Form l r U) (q : Regime a l) (hr : r ≤ 1) (hs : R < r) :
    Size l R 13 (heat a (wave a U)) :=
  ((h.second q hr hs).mul (power_size ..)).right (fixed_size ..)

end Picard
end DelayedHopf
