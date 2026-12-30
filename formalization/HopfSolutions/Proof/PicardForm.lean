module

public import HopfSolutions.Proof.PicardLipschitz

/-! Logarithmic corrections with a smaller radial component. -/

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

structure Form (l : Filter Frame) (r : ℝ) (U : Family) : Prop where
  reg : Regular l r U
  small : Size l r 4 U
  radial : Size l r 12 (pair U)

lemma Form.narrow (h : Form l r U) (hr : R ≤ r) : Form l R U :=
  ⟨h.reg.narrow hr,h.small.narrow hr,h.radial.narrow hr⟩

lemma Form.zero (l r) : Form l r 0 := by
  refine ⟨Regular.zero ..,Size.zero ..,?_⟩
  exact (Size.zero l r 12).paired

def background (a : Data) := rotation a*initial
def frozen (a : Data) := rotation a*center
def wave (a : Data) (U : Family) := background a*expF U
def reciprocal (a : Data) (U : Family) := (rotation a)⁻¹*initial⁻¹*expF (-U)

lemma background_regular (q : Regime a l) (r) : Regular l r (background a) :=
  (rotation_regular ..).mul (initial_regular q r)

lemma background_size (q : Regime a l) : Size l 1 0 (background a) :=
  (initial_size q).left (rotation_size ..)

lemma background_variation (q : Regime a l) : Size l 1 2 (background a-frozen a) := by
  rw [background,frozen,← mul_sub]
  exact (initial_variation q).left (rotation_size ..)

lemma Form.wave_reg (h : Form l r U) (q : Regime a l) : Regular l r (wave a U) :=
  (background_regular q r).mul h.reg.exp

lemma Form.wave_size (h : Form l r U) (q : Regime a l) (hr : r ≤ 1) :
    Size l r 0 (wave a U) :=
  (h.small.exp q.vanishes (by decide)).left ((background_size q).narrow hr)

lemma Form.wave_change (h : Form l r U) (q : Regime a l) (hr : r ≤ 1) :
    Size l r 4 (wave a U-background a) := by
  have h₁ := (h.small.increment q.vanishes (by decide)).left ((background_size q).narrow hr)
  rwa [mul_sub,mul_one] at h₁

end Picard
end DelayedHopf
