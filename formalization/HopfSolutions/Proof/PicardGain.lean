module

public import HopfSolutions.Proof.PicardLoad

/-! A gain of eleven eighth powers for the difference of the inhomogeneous terms. -/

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

lemma rev_sub (U V) : rev (U-V) = rev U-rev V := by
  funext d t z
  simp only [rev,mirror,Pi.sub_apply,map_sub]

lemma pair_sub (U V) : pair (U-V) = pair U-pair V := by
  rw [pair,rev_sub,pair,pair]
  abel

lemma Size.pair_sub (h : Size l r n (U-V)) : Size l r n (pair U-pair V) := by
  rw [← Picard.pair_sub]
  exact h.paired

lemma Size.cubic_sub (h : Size l r n (U-V)) (q : Regime a l) (hr : r ≤ 1)
    (hn : 0 < n) (hu : Form l r U) (hv : Form l r V) :
    Size l r (n+12) (cubic a U-cubic a V) := by
  rw [cubic,cubic,← mul_sub,sub_sub_sub_comm,← mul_sub,← mul_sub]
  apply Size.left _ (reaction_size q r)
  apply Size.sub
  · rw [mul_comm]
    exact (h.pair_sub.exp_sub hv.radial q.vanishes hn (by decide)).mul
      ((defect_size q).narrow hr)
  exact (h.pair_sub.rem_sub hu.radial hv.radial q.vanishes hn (by decide)).left (base_size q r)

lemma Size.drive_sub (h : Size l r n (U-V)) (q : Regime a l) (hr : r ≤ 1) (hs : R < r)
    (hn : 0 < n) (hu : Form l r U) (hv : Form l r V) :
    Size l R (n+11) (drive a U-drive a V) := by
  rw [drive,drive,add_sub_add_right_eq_sub]
  exact heat_sub a (h.wave_sub q hr hn hv) (hu.wave_reg q) (hv.wave_reg q)
    (hu.wave_size q hr) (hv.wave_size q hr) hs

lemma Size.motion_sub (h : Size l r n (U-V)) (q : Regime a l) (hr : r ≤ 1) (hs : R < r)
    (hn : 0 < n) (hu : Form l r U) (hv : Form l r V) :
    Size l R (n+11) (motion a U-motion a V) := by
  rw [motion,motion,add_sub_add_right_eq_sub]
  have hh (a b c d : Family) : a*b-c*d = (a-c)*b+(b-d)*c := by ring
  rw [hh]
  exact ((h.drive_sub q hr hs hn hu hv).right ((hu.inverse_size q hr).narrow hs.le)).add
    (((h.inverse_sub q hr hn hv).narrow hs.le).mul
      ((hv.drive_size q hr hs).weaken (by decide : 11 ≤ 13)))

lemma Size.gain (h : Size l r n (U-V)) (q : Regime a l) (hr : r ≤ 1) (hs : R < r)
    (hn : 0 < n) (hu : Form l r U) (hv : Form l r V) :
    Size l R (n+11) (load a U-load a V) := by
  rw [load,load,add_sub_add_comm]
  exact (h.motion_sub q hr hs hn hu hv).add
    (((h.cubic_sub q hr hn hu hv).narrow hs.le).weaken (Nat.le_succ _))

end Picard
end DelayedHopf
