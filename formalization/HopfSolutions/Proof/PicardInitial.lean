module

public import HopfSolutions.Proof.PicardFilter

/-! Uniform order of the initial polynomial and of its departure from the center value. -/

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

lemma scale_two (d : Frame) : scale d 2 = d.η ^ (1/4:ℝ) := by rw [scale_eq]; norm_num
lemma scale_four (d : Frame) : scale d 4 = √d.η := by
  rw [scale_eq,Real.sqrt_eq_rpow]; norm_num
lemma scale_eight (d : Frame) : scale d 8 = d.η := by rw [scale_eq]; norm_num
lemma scale_twelve (d : Frame) : scale d 12 = d.η ^ (3/2:ℝ) := by rw [scale_eq]; norm_num
lemma scale_sixteen (d : Frame) : scale d 16 = d.η^2 := by
  rw [show (16:ℕ) = 8+8 by rfl,scale_add,scale_eight,sq]

def initial : Family := fun d _ => d.f
def center : Family := fun d _ _ => d.f 0

lemma initial_regular (q : Regime a l) (r) : Regular l r initial := by
  obtain ⟨_,_,_,_,h⟩ := q.data
  filter_upwards [h] with d hd
  obtain ⟨u,hu⟩ := hd.seed
  exact ⟨fun _ _ z _ => hu.entire.analyticAt z, fun _ _ => continuousOn_const⟩

lemma center_regular (l r) : Regular l r center :=
  Eventually.of_forall fun _ => ⟨fun _ _ _ _ => analyticAt_const,fun _ _ => continuousOn_const⟩

lemma in_width (h : 24*(Persist.radius d.η) ≤ Fast.width d.η/4) (hz : z ∈ patch d 1) :
    ‖z‖ ≤ Fast.width d.η := by
  have hh := patch_iff.mp hz
  linarith only [h,hh,norm_nonneg z]

lemma initial_size (q : Regime a l) : Size l 1 0 initial := by
  obtain ⟨A,_,hA,_,h⟩ := q.data
  refine ⟨A,hA,?_⟩
  filter_upwards [h,q.vanishes.eventually shrink] with d hd hs t _ z hz
  obtain ⟨_,hu⟩ := hd.seed
  rw [scale_zero,mul_one]
  exact hu.size _ (in_width hs hz)

lemma initial_variation (q : Regime a l) : Size l 1 2 (initial-center) := by
  obtain ⟨A,_,hA,_,h⟩ := q.data
  refine ⟨A,hA,?_⟩
  filter_upwards [h,q.vanishes.eventually shrink] with d hd hs t _ z hz
  obtain ⟨_,hu⟩ := hd.seed
  rw [scale_two]
  exact hu.variation _ (in_width hs hz)

end Picard
end DelayedHopf
