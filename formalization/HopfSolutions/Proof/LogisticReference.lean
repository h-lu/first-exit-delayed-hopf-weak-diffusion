module

public import HopfSolutions.Proof.LogisticAngular

/-! A complex reference trajectory including its phase at a zero seed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Logistic

variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p P ρ s t y z x r l M D w : ℝ}
variable {X : Space} {u : Trajectory} {e : Extraction} {d : ℕ} {V : Variations}

def direction (ζ : ℂ) : ℂ := if ζ = 0 then 1 else ζ/‖ζ‖

lemma unit (ζ : ℂ) : ‖direction ζ‖ = 1 := by
  by_cases h : ζ = 0 <;> simp [direction,h]

lemma recover (ζ : ℂ) : direction ζ*(‖ζ‖:ℂ) = ζ := by
  by_cases h : ζ = 0
  · simp [h]
  rw [direction,ite_eq_right h,div_mul_cancel₀ _ (by exact_mod_cast (norm_ne_zero_iff.mpr h))]

def turn (p P χ : ℝ) (ζ : ℂ) := axis p P χ ‖ζ‖ (direction ζ)
def model (p P χ : ℝ) (ζ : ℂ) (t : ℝ) :=
  turn p P χ ζ t * (radius P (ray p ‖ζ‖ t) : ℂ)

def defect (p P s w : ℝ) := (s-P)+(P-p)*(1-w/P)

lemma turn_norm (p P χ ζ t) : ‖turn p P χ ζ t‖ = 1 := axis_norm (unit ζ) .. 

lemma model_norm (hp : 0 < P) (p χ ζ t) :
    ‖model p P χ ζ t‖ = radius P (ray p ‖ζ‖ t) := by
  rw [model,norm_mul,turn_norm,one_mul,Complex.norm_real,Real.norm_of_nonneg
    (radius_nn hp (by unfold ray; positivity))]

lemma model_sq (hp : 0 < P) (p χ ζ t) :
    ‖model p P χ ζ t‖^2 = curve P (ray p ‖ζ‖ t) := by
  rw [model_norm hp,radius_sq hp]

lemma model_le (hp : 0 < P) (p χ ζ t) :
    ‖model p P χ ζ t‖ ≤ ray p ‖ζ‖ t := by
  rw [model_norm hp]
  exact radius_le hp (by unfold ray; positivity)

lemma init_gap (hp : 0 < P) (p χ ζ) : ‖ζ-model p P χ ζ 0‖ ≤ ‖ζ‖^3/P := by
  have ht : turn p P χ ζ 0 = direction ζ := by simp [turn,axis,angle_zero]
  rw [model,ht,show ray p ‖ζ‖ 0 = ‖ζ‖ by simp [ray]]
  conv_lhs => arg 1; lhs; rw [← recover ζ]
  rw [← mul_sub,norm_mul,unit,one_mul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (radius_le hp (norm_nonneg _)))]
  exact radius_gap hp (norm_nonneg _)

lemma model_deriv (hp : 0 < p) (hP : 0 < P) (s : ℝ) (χ ζ t) :
    let z := model p P χ ζ t
    HasDerivAt (model p P χ ζ)
      (((s:ℂ)-Complex.I-beta χ*(‖z‖:ℂ)^2)*z - (defect p P s (‖z‖^2):ℂ)*z) t := by
  dsimp only
  rw [← Complex.ofReal_pow,model_sq hP]
  have h := (axis_deriv hp hP χ ‖ζ‖ (direction ζ) t).mul
    (radius_deriv hP p ‖ζ‖ t).ofReal_comp
  convert h using 1
  · rfl
  unfold model turn beta defect
  push_cast
  have h₁ := Complex.ofReal_ne_zero.mpr hP.ne'
  field_simp
  ring

end Logistic
end DelayedHopf
