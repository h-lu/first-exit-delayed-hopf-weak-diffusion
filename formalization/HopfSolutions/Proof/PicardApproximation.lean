module

public import HopfSolutions.Proof.PicardIterate

/-! A uniform logarithmic approximation with residual of order sixteen. -/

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

structure Approximation (a : Data) (l : Filter Frame) (F : Family) : Prop where
  reg : Regular l (3/4) F
  size : Size l (3/4) 12 F
  error : Size l (1/2) 128 (F-load a (solve a F))

theorem approximation (q : Regime a l) : ∃ F, Approximation a l F := by
  obtain ⟨U,h⟩ := iterate q 38 (by norm_num : (0:ℝ) < 3/4) (by norm_num)
  have he := h.change.gain q h.range (by norm_num : (1:ℝ)/2 < 3/4) (by decide)
    (h.after q) h.before
  refine ⟨load a U,h.source,h.size,?_⟩
  rw [← neg_sub]
  exact he.neg.weaken (by decide)

def field (a : Data) (F : Family) := wave a (solve a F)
def rateField (a : Data) (F : Family) : Family :=
  fun d t z => (speed d.χ (plateau a d.η)+velocity a F d t z)*field a F d t z

namespace Approximation

variable (h : Approximation a l F) (q : Regime a l)
include h q

lemma form : Form l (3/4) (solve a F) := solution_form q h.reg h.size

lemma field_reg : Regular l (3/4) (field a F) := (h.form q).wave_reg q

lemma field_size : Size l (3/4) 0 (field a F) := (h.form q).wave_size q (by norm_num)

lemma field_error : Size l (1/2) 128 ((F-load a (solve a F))*field a F) :=
  h.error.right ((h.field_size q).narrow (by norm_num))

end Approximation

end Picard
end DelayedHopf
