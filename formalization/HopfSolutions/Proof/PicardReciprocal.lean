module

public import HopfSolutions.Proof.PicardForm

/-! The approximate oscillation, its inverse and their variation under one correction. -/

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

lemma Form.inverse_reg (h : Form l r U) (q : Regime a l) (hr : r ≤ 1) :
    Regular l r (reciprocal a U) :=
  (((rotation_regular a l r).reciprocal (rotation_away ..)).mul
    ((initial_regular q r).reciprocal ((initial_away q).narrow hr))).mul h.reg.neg.exp

lemma inverse_base_size (q : Regime a l) (hr : r ≤ 1) :
    Size l r 0 ((rotation a)⁻¹*initial⁻¹) :=
  ((inverse_size q).narrow hr).left (rev_rotation_size ..)

lemma Form.inverse_size (h : Form l r U) (q : Regime a l) (hr : r ≤ 1) :
    Size l r 0 (reciprocal a U) :=
  (h.small.neg.exp q.vanishes (by decide)).left (inverse_base_size q hr)

lemma inverse_eq (hf : initial d t z ≠ 0) (a U) :
    reciprocal a U d t z * wave a U d t z = 1 := by
  have ht : rotation a d t z ≠ 0 := Complex.exp_ne_zero _
  simp only [wave,background,reciprocal,Pi.mul_apply,Pi.inv_apply,Pi.neg_apply,
    expF,Complex.exp_neg]
  rw [← mul_inv,← mul_inv,inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero ht hf) (Complex.exp_ne_zero _))]

lemma Size.wave_sub (h : Size l r n (U-V)) (q : Regime a l) (hr : r ≤ 1)
    (hn : 0 < n) (hv : Form l r V) : Size l r n (wave a U-wave a V) := by
  rw [wave,wave,← mul_sub]
  exact (h.exp_sub hv.small q.vanishes hn (by decide)).left ((background_size q).narrow hr)

lemma Size.inverse_sub (h : Size l r n (U-V)) (q : Regime a l) (hr : r ≤ 1)
    (hn : 0 < n) (hv : Form l r V) : Size l r n (reciprocal a U-reciprocal a V) := by
  have hh : Size l r n (-U- -V) := by rw [neg_sub_neg,← neg_sub U V]; exact h.neg
  rw [reciprocal,reciprocal,← mul_sub]
  exact (hh.exp_sub hv.small.neg q.vanishes hn (by decide)).left (inverse_base_size q hr)

end Picard
end DelayedHopf
