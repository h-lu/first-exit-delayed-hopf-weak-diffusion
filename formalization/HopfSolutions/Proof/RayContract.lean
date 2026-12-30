module

public import HopfSolutions.Proof.RayIterates

/-! A uniform contraction estimate for differences, with an exponential weight along each radius. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DiskFlow


open Carrier

variable {u w : State} {d D t M E : ℝ} {v : ℂ} {f g : ℂ → State}

def Cap (M : ℝ) (u : State) := ∀ i, ‖u i‖ ≤ M

lemma mix_bound (h : Cap M u) (i) : ‖mix u i‖ ≤ 3*M :=
  (mix_le ..).trans (by linarith [h i,h i.other])

lemma mix_diff (he : ∀ i, ‖u i-w i‖ ≤ E) (i : Side) :
    ‖mix u i-mix w i‖ ≤ 3*E := by
  rw [mix,mix,add_sub_add_comm,← mul_sub]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_ofNat]
  linarith [he i,he i.other]

lemma rhs_diff (hu : Cap M u) (hw : Cap M w) (he : ∀ i, ‖u i-w i‖ ≤ E) (i : Side) :
    ‖rhs u i-rhs w i‖ ≤ 12*M*E := by
  rw [show rhs u i - rhs w i =
    2*(u i-w i)*mix u i + 2*w i*(mix u i-mix w i) by unfold rhs; ring]
  apply (norm_add_le ..).trans
  simp only [norm_mul,Complex.norm_ofNat]
  have hM := (norm_nonneg _).trans (hu i)
  have hE := (norm_nonneg _).trans (he i)
  exact (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (he i) zero_le_two)
    (mix_bound hu i) (norm_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left (hw i) zero_le_two)
    (mix_diff he i) (norm_nonneg _) (by positivity))).trans_eq (by ring)

def RadialBound (d M : ℝ) (f : ℂ → State) :=
  ∀ v, ‖v‖ ≤ d → Cap M (f v)

def Close (d M E : ℝ) (f g : ℂ → State) :=
  ∀ v, ‖v‖ ≤ d → ∀ i, ‖f v i - g v i‖ ≤ E*Real.exp (24*M*‖v‖)

def Regular (d : ℝ) (f : ℂ → State) :=
  ∀ i, ContinuousOn (fun v => f v i) (Metric.closedBall 0 d)

lemma regular (u : State) (n : ℕ) (d : ℝ) : Regular d (iterate u n) :=
  fun j => ((continuous_iterate n j).comp (continuous_const.prodMk continuous_id)).continuousOn

lemma distance_zero (hM : 0 ≤ M) (hf : RadialBound d M f) (hg : RadialBound d M g) :
    Close d M (2*M) f g := by
  intro z hz i
  refine (norm_sub_le ..).trans ((add_le_add (hf z hz i) (hg z hz i)).trans ?_)
  rw [← two_mul]
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

def cost (M E r t : ℝ) := r * (12*M*(E*Real.exp (24*M*(r*t))))

lemma cost_int (M E r : ℝ) (h : 0 ≤ E) :
    (∫ t in (0:ℝ)..1, cost M E r t) ≤ E/2 * Real.exp (24*M*r) := by
  have h1 (t : ℝ) : HasDerivAt (fun t => E/2 * Real.exp (24*M*(r*t))) (cost M E r t) t := by
    convert ((((hasDerivAt_id' t).const_mul r).const_mul (24*M)).exp.const_mul (E/2)) using 1
    unfold cost
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)
    ((show Continuous (cost M E r) by unfold cost; fun_prop).intervalIntegrable ..),mul_one]
  exact sub_le_self _ (by positivity)

lemma integrable (hf : Regular d f) (hv : ‖v‖ ≤ d) (i : Side) :
    IntervalIntegrable (fun t => v * rhs (f (radial v t)) i) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  have hh (j) : ContinuousOn (fun t => f (radial v t) j) (Icc (0:ℝ) 1) := by
    apply (hf j).comp (show ContinuousOn (radial v) _ by unfold radial; fun_prop)
    intro t ht
    simpa [Metric.mem_closedBall] using (radial_le v ht).trans hv
  exact continuousOn_const.mul ((continuousOn_const.mul (hh i)).mul
    ((hh i).add (continuousOn_const.mul (hh i.other))))

lemma contract (u : State) (hf : RadialBound d M f) (hg : RadialBound d M g)
    (hf' : Regular d f) (hg' : Regular d g) (h : 0 ≤ E) (he : Close d M E f g) :
    Close d M (E/2) (step u f) (step u g) := by
  intro v hv i
  rw [step,step,add_sub_add_left_eq_sub,← intervalIntegral.integral_sub
    (integrable hf' hv i) (integrable hg' hv i)]
  apply le_trans _ (cost_int M E ‖v‖ h)
  apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
    ((show Continuous (cost M E ‖v‖) by unfold cost; fun_prop).intervalIntegrable ..)
  refine Eventually.of_forall fun t ht => ?_
  have hh := (radial_le v ⟨ht.1.le,ht.2⟩).trans hv
  rw [← mul_sub,norm_mul,cost,← norm_radial _ ht.1.le]
  exact mul_le_mul_of_nonneg_left (rhs_diff (hf _ hh) (hg _ hh) (he _ hh) i) (norm_nonneg _)

end DiskFlow
end DelayedHopf
