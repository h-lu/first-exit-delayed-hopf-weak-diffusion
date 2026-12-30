module

public import HopfSolutions.Proof.PicardLinear

/-! Order estimates for the full time evolution, including the exact radial gain. -/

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

lemma Regular.solution (hf : Regular l r F) (h : Size l r n F) (ha : a.Valid) :
    Regular l r (solve a F) :=
  (hf.free h).add (((reaction_regular ..).mul (Regular.fixed ..)).mul
    ((hf.paired.damp h.paired ha).sub (hf.free h).paired))

lemma Size.solution (h : Size l r (n+8) F) (q : Regime a l) :
    Size l r n (solve a F) :=
  h.free.add ((((h.paired.damp q.valid).weaken (Nat.le_add_right n 8)).sub h.free.paired).left
    ((reaction_size q r).right (fixed_size ..)))

lemma solution_form (q : Regime a l) (hf : Regular l r F) (h : Size l r 12 F) :
    Form l r (solve a F) := by
  refine ⟨hf.solution h q.valid,h.solution (n := 4) q,?_⟩
  rw [pair_solve]
  exact h.paired.damp q.valid

lemma Size.solution_sub (h : Size l r (n+8) (F-G)) (q : Regime a l)
    (hf : Regular l r F) (hg : Regular l r G) :
    Size l r n (solve a F-solve a G) := by
  apply (h.solution q).congr
  filter_upwards [hf,hg,hf.paired,hg.paired] with d hf' hg' hp hq t ht z hz
  exact solve_sub a hf' hg' hp hq ht hz

lemma solution_velocity (q : Regime a l) (hf : Regular l r F) (h : Size l r 12 F) :
    Regular l r (velocity a F) ∧ Size l r 12 (velocity a F) := by
  have hs := solution_form q hf h
  exact ⟨hf.sub (((reaction_regular ..).mul (base_regular ..)).mul hs.reg.paired),
    h.sub (hs.radial.left ((reaction_size q r).right (base_size q r)))⟩

end Picard
end DelayedHopf
