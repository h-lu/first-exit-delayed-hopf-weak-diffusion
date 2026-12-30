module

public import HopfSolutions.Proof.RebuildDirection

/-! Time derivative after summing the modes. Composition with the slow clock retains one-sided derivatives at both ends. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Rebuild

open Growth Tracks Passage Spectral Wiener Cells

variable {a : Data} {b : Setup} {η χ r R Z x y t s A B C D K : ℝ}
variable {m d k : ℕ} {i : Channel} {n j : ℤ} {X : Space} {P Q : ℕ → ℂ}
variable {p q : ℤ → ℂ} {u v : Jet} {J W : ℂ → Jet} {z w : ℂ}
variable {N₀ : ℤ} {F G H : ℕ → ℤ → ℂ}
variable {c : Coeff} {χ₀ : ℝ} {T : Frame} {G₀ : Trace}

lemma time_line (ha : a.Valid) (hr : Regular a x c (triangle a x y) J W)
    (hh : ∀ s ∈ Icc x y, Bound (realD a c J W s) A)
    (ht : t ∈ Icc x y) (N₀ X Z i d) :
    HasDerivWithinAt (fun s : ℝ => synth N₀ X Z (line (J s) i d))
      (synth N₀ X Z (line (realD a c J W t) i d)) (Icc x y) t := by
  apply dsum (f := fun n s => phase N₀ X Z n * J s i n d)
    (g := fun n s => phase N₀ X Z n * realD a c J W s i n d)
    (convex_Icc x y) ht _ _ (sqTail_sum.mul_left A)
  · intro n s hs
    rw [norm_mul,phase_norm,one_mul]
    exact hh s hs i n d
  · exact fun s hs => (synth_sum (hr.good.lines (axis ha hs) i d) N₀ X Z).summable
  intro n s hs
  have hd := (hr.deriv _ (axis ha hs) i n d).comp_hasDerivWithinAt s
    ((hasDerivAt_id' s).ofReal_comp.hasDerivWithinAt) (fun r hr => axis ha hr)
  rw [Complex.ofReal_one] at hd
  exact hd.const_mul _

lemma time_value (ha : a.Valid) (hr : Regular a x c (triangle a x y) J W)
    (hh : ∀ s ∈ Icc x y, Bound (realD a c J W s) A)
    (ht : t ∈ Icc x y) (m N₀ X Z i) :
    HasDerivWithinAt (fun s : ℝ => value m N₀ X Z (line (J s) i))
      (value m N₀ X Z (line (realD a c J W t) i)) (Icc x y) t :=
  HasDerivWithinAt.fun_sum (u := Finset.range (m+1)) fun d _ =>
    (time_line ha hr hh ht N₀ X Z i d).mul_const ((Z:ℂ)^d)

def clock (a : Data) (η s : ℝ) := (s-s₀ a η)/η^3

lemma clock_slow (a : Data) (he : 0 < η) (t : ℝ) : clock a η (slow a η t) = t := by
  rw [clock,slow,add_sub_cancel_left,mul_div_cancel_left₀ _ (pow_pos he _).ne']

lemma slow_clock (a : Data) (he : 0 < η) (s : ℝ) : slow a η (clock a η s) = s := by
  rw [clock,slow,mul_div_cancel₀ _ (pow_pos he _).ne',add_sub_cancel]

lemma clock_maps (a : Data) (he : 0 < η) (x y : ℝ) :
    MapsTo (clock a η) (Icc (slow a η x) (slow a η y)) (Icc x y) := by
  intro s hs
  have hm := slow_mono (a := a) he
  exact ⟨hm.le_iff_le.mp (by rw [slow_clock a he]; exact hs.1),
    hm.le_iff_le.mp (by rw [slow_clock a he]; exact hs.2)⟩

lemma clock_deriv (he : 0 < η) {f : ℝ → ℂ} (hf : HasDerivWithinAt f z (Icc x y)
    (clock a η s)) :
    HasDerivWithinAt (fun r => f (clock a η r))
      ((1/η^3:ℝ) • z) (Icc (slow a η x) (slow a η y)) s :=
  hf.scomp s (((hasDerivAt_id' s).sub_const (s₀ a η)).div_const _).hasDerivWithinAt
    (clock_maps a he x y)

lemma scale_clock (he : 0 < η) (z : ℂ) :
    (eps η : ℂ) * ((1/η^3:ℝ) • z) = η*z := by
  rw [Complex.real_smul,eps]
  push_cast
  have hn : (η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  field_simp

end Rebuild
end DelayedHopf
