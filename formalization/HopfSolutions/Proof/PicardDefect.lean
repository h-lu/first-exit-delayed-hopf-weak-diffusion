module

public import HopfSolutions.Proof.PicardInitial

/-! Bounds for the plateau, the complex reaction coefficient, and the initial radial defect. -/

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

def base (a : Data) : Family := fun d _ _ => ((plateau a d.η):ℂ)
def reaction : Family := fun d _ _ => beta d.χ
def defect (a : Data) := base a-initial*rev initial

lemma base_regular (a l r) : Regular l r (base a) :=
  Eventually.of_forall fun _ => ⟨fun _ _ _ _ => analyticAt_const,fun _ _ => continuousOn_const⟩

lemma base_size (q : Regime a l) (r) : Size l r 0 (base a) := by
  refine ⟨2,zero_lt_two,?_⟩
  filter_upwards [q.plateau] with d hd t _ z _
  rw [base,Complex.norm_real,Real.norm_of_nonneg hd.2.1.le,scale_zero,mul_one]
  exact hd.2.2

lemma reaction_regular (l r) : Regular l r reaction :=
  Eventually.of_forall fun _ => ⟨fun _ _ _ _ => analyticAt_const,fun _ _ => continuousOn_const⟩

lemma beta_le (hc : |χ| ≤ 1) : ‖beta χ‖ ≤ 2 := by
  unfold beta
  apply (norm_add_le ..).trans
  rw [norm_one,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs]
  linarith

lemma reaction_size (q : Regime a l) (r) : Size l r 0 reaction := by
  refine ⟨2,zero_lt_two,?_⟩
  filter_upwards [q.phase] with d hd t _ z _
  rw [scale_zero,mul_one]
  exact beta_le hd

lemma defect_regular (q : Regime a l) (r) : Regular l r (defect a) :=
  (base_regular ..).sub ((initial_regular q r).mul (initial_regular q r).reflected)

lemma defect_size (q : Regime a l) : Size l 1 12 (defect a) := by
  obtain ⟨A,_,hA,_,h⟩ := q.data
  refine ⟨diskCost A,diskCost_pos hA,?_⟩
  filter_upwards [h,q.plateau,q.vanishes.eventually shrink] with d hd hp hs t _ z hz
  obtain ⟨_,hu⟩ := hd.seed
  rw [scale_twelve]
  exact hu.radial d.small.1 hA hp.2 hs (by simpa using (patch_iff.mp hz).le)

end Picard
end DelayedHopf
