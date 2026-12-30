module

public import HopfSolutions.Proof.PicardSolve

/-! Finite Picard iteration with a positive final radius and explicit improvement of order. -/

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

structure Step (a : Data) (l : Filter Frame) (r : ℝ) (U : Family) (n : ℕ) : Prop where
  positive : 0 < r
  range : r ≤ 1
  before : Form l r U
  source : Regular l r (load a U)
  size : Size l r 12 (load a U)
  change : Size l r (4+3*n) (solve a (load a U)-U)

lemma first (q : Regime a l) (hp : 0 < r) (hr : r < 1) : Step a l r 0 0 := by
  have hu := Form.zero l 1
  have hs := hu.load_size q le_rfl hr
  refine ⟨hp,hr.le,Form.zero ..,hu.load_reg q le_rfl hr,hs,?_⟩
  rw [sub_zero]
  exact hs.solution (n := 4) q

lemma Step.after (h : Step a l r U n) (q : Regime a l) :
    Form l r (solve a (load a U)) := solution_form q h.source h.size

lemma Step.next (h : Step a l r U n) (q : Regime a l) (hp : 0 < R) (hr : R < r) :
    Step a l R (solve a (load a U)) (n+1) := by
  have hv := h.after q
  have hg := hv.load_reg q h.range hr
  have h₁ := h.change.gain q h.range hr (by omega) hv h.before
  refine ⟨hp,hr.le.trans h.range,hv.narrow hr.le,hg,
    hv.load_size q h.range hr,?_⟩
  rw [show 4+3*n+11 = 4+3*(n+1)+8 by omega] at h₁
  exact h₁.solution_sub q hg (h.source.narrow hr.le)

theorem iterate (q : Regime a l) (n) (hp : 0 < r) (hr : r < 1) : ∃ U, Step a l r U n := by
  induction n generalizing r with
  | zero => exact ⟨_,first q hp hr⟩
  | succ n ih =>
    obtain ⟨U,hu⟩ := ih (r := (1+r)/2) (by positivity) (by linarith)
    exact ⟨_,hu.next q hp (by linarith)⟩

end Picard
end DelayedHopf
