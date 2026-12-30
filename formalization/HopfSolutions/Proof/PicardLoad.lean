module

public import HopfSolutions.Proof.PicardVariation

/-! The inhomogeneous term after extracting linear radial damping in logarithmic variables. -/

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

def drive (a : Data) (U : Family) := heat a (wave a U)+feed a

def motion (a : Data) (U : Family) := drive a U*reciprocal a U+drift a

def cubic (a : Data) (U : Family) :=
  reaction*(defect a*expF (pair U)-base a*remainder (pair U))

def load (a : Data) (U : Family) := motion a U+cubic a U

lemma Form.drive_reg (h : Form l r U) (q : Regime a l) (hr : r ≤ 1) (hs : R < r) :
    Regular l R (drive a U) :=
  (heat_regular a (h.wave_reg q) (h.wave_size q hr) hs).add ((power_regular ..).mul
    ((supply_regular q).narrow (hs.le.trans hr)))

lemma Form.drive_size (h : Form l r U) (q : Regime a l) (hr : r ≤ 1) (hs : R < r) :
    Size l R 13 (drive a U) :=
  (h.diffusion q hr hs).add (((power_size l R 16).right
    ((supply_size q).narrow (hs.le.trans hr))).weaken (by decide))

lemma Form.motion_reg (h : Form l r U) (q : Regime a l) (hr : r ≤ 1) (hs : R < r) :
    Regular l R (motion a U) :=
  ((h.drive_reg q hr hs).mul ((h.inverse_reg q hr).narrow hs.le)).add (drift_regular ..)

lemma Form.motion_size (h : Form l r U) (q : Regime a l) (hr : r ≤ 1) (hs : R < r) :
    Size l R 13 (motion a U) :=
  ((h.drive_size q hr hs).right ((h.inverse_size q hr).narrow hs.le)).add
    ((drift_size q R).weaken (by decide))

lemma Form.cubic_reg (h : Form l r U) (q : Regime a l) : Regular l r (cubic a U) :=
  (reaction_regular ..).mul (((defect_regular q r).mul h.reg.paired.exp).sub
    ((base_regular ..).mul h.reg.paired.rem))

lemma Form.cubic_size (h : Form l r U) (q : Regime a l) (hr : r ≤ 1) :
    Size l r 12 (cubic a U) :=
  ((((defect_size q).narrow hr).right (h.radial.exp q.vanishes (by decide))).sub
    (((h.radial.rem q.vanishes (by decide)).left (base_size q r)).weaken (by decide))).left
      (reaction_size q r)

lemma Form.load_reg (h : Form l r U) (q : Regime a l) (hr : r ≤ 1) (hs : R < r) :
    Regular l R (load a U) :=
  (h.motion_reg q hr hs).add ((h.cubic_reg q).narrow hs.le)

lemma Form.load_size (h : Form l r U) (q : Regime a l) (hr : r ≤ 1) (hs : R < r) :
    Size l R 12 (load a U) :=
  ((h.motion_size q hr hs).weaken (by decide)).add ((h.cubic_size q hr).narrow hs.le)

end Picard
end DelayedHopf
