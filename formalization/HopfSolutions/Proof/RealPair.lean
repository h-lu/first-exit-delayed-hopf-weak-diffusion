module

public import HopfSolutions.Proof.CarrierTime

/-! Existence and uniqueness for the real pair with its prescribed past, independently at every spatial point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Carrier


def initial (a : Data) (η : ℝ) (X : Space) : State := fun i => Cwave a η i X

def evolve (a : Data) (η χ : ℝ) : Waves :=
  fun i t X => factor a t * solution χ (initial a η X) (r a t) i

def atSpace (A : Waves) (X : Space) (t : ℝ) : State := fun i => A i t X

def reduced (a : Data) (A : Waves) (X : Space) (t : ℝ) : State :=
  undo a t • atSpace A X t

lemma initial_cont (a : Data) (η : ℝ) : Continuous (initial a η) :=
  continuous_pi fun i => Clock.C_cont a η i

variable {a : Data} {η χ : ℝ} {A : Waves}

lemma evolve_cont (ha : a.Valid) (η χ : ℝ) (i : Side) (t : ℝ) :
    Continuous (evolve a η χ i t) :=
  continuous_const.mul ((continuous_apply i).comp
    ((solution_cont χ (r_pos ha t).le).comp (initial_cont a η)))

lemma evolve_reduced (a : Data) (η χ : ℝ) (X : Space) (t : ℝ) :
    reduced a (evolve a η χ) X t = solution χ (initial a η X) (r a t) := by
  ext1 i
  rw [reduced, Pi.smul_apply, smul_eq_mul, atSpace, evolve,← mul_assoc,undo_factor,one_mul]

lemma evolve_past (ha : a.Valid) (η χ : ℝ) (X : Space) (i : Side) :
    Tendsto (fun t : ℝ => undo a t * evolve a η χ i t X) atBot (𝓝 (Cwave a η i X)) := by
  have := tendsto_pi_nhds.mp
    ((solution_limit χ (initial a η X)).comp (r_tendsto ha)) i
  exact this.congr (fun t => (congrFun (evolve_reduced a η χ X t) i).symm)

lemma evolve_ode (ha : a.Valid) (η χ : ℝ) (X : Space) (t : ℝ) (i : Side) :
    HasDerivAt (fun t => evolve a η χ i t X)
      (a.lam * evolve a η χ i t X + rhs χ (atSpace (evolve a η χ) X t) i) t := by
  let p := solution χ (initial a η X)
  have h : HasDerivAt (fun s => p s i) (rhs χ (p (r a t)) i) (r a t) :=
    hasDerivAt_pi.mp (solution_deriv χ _ (r_pos ha t)) i
  have he : atSpace (evolve a η χ) X t = factor a t • p (r a t) := rfl
  rw [he, rhs_mul, norm_factor_sq]
  change HasDerivAt (fun t => factor a t * p (r a t) i)
    (a.lam * (factor a t * p (r a t) i) + _) t
  convert (factor_deriv a t).mul (h.scomp t (r_deriv ha t)) using 1
  · rfl
  · simp only [Function.comp_apply,Complex.real_smul]
    ring

theorem is_pair (ha : a.Valid) (η χ : ℝ) : CarrierPair a η χ (evolve a η χ) := by
  intro i
  refine ⟨evolve_cont ha η χ i, fun X => ⟨evolve_past ha η χ X i,?_⟩⟩
  intro t
  have h := evolve_ode ha η χ X t i
  simp only [rhs,atSpace,intensity,neg_mul,← sub_eq_add_neg] at h
  exact h

lemma recover (a : Data) (A : Waves) (X : Space) (t : ℝ) :
    factor a t • reduced a A X t = atSpace A X t := by
  rw [reduced,smul_smul,factor_undo,one_smul]

lemma reduced_ode (h : CarrierPair a η χ A) (X : Space) (t : ℝ) :
    HasDerivAt (reduced a A X) (Real.exp (2*a.M*t) • rhs χ (reduced a A X t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hd : HasDerivAt (fun s => A i s X)
      (a.lam * A i t X + rhs χ (atSpace A X t) i) t := by
    simp only [rhs,atSpace,intensity,neg_mul,← sub_eq_add_neg]
    exact ((h i).2 X).2 t
  rw [← recover a A X t, rhs_mul, norm_factor_sq] at hd
  convert (undo_deriv a t).mul hd using 1
  · rfl
  · simp only [Pi.smul_apply,Complex.real_smul]
    linear_combination -((Real.exp (2*a.M*t):ℂ) * rhs χ (reduced a A X t) i) * (undo_factor a t)

lemma reduced_solution (ha : a.Valid) (h : CarrierPair a η χ A) (X : Space) :
    Flow.From (rhs χ) (initial a η X) (reduced a A X ∘ inv a) := by
  constructor
  · apply tendsto_pi_nhds.mpr
    intro i
    exact ((h i).2 X).1.comp (inv_tendsto ha)
  intro s hs
  have hd := (reduced_ode h X (inv a s)).scomp s (inv_deriv ha hs)
  rw [exp_inv ha hs,inv_smul_smul₀ (mul_pos (mul_pos zero_lt_two ha.M_pos) hs).ne'] at hd
  exact hd

lemma pair_eq (ha : a.Valid) (h : CarrierPair a η χ A) : A = evolve a η χ := by
  funext i t X
  have hv := Flow.From.unique (smooth χ) (inward χ) (reduced_solution ha h X)
    (reduced_solution ha (is_pair ha η χ) X) (r_pos ha t)
  simp only [Function.comp_apply,inv_r ha] at hv
  have he := congrArg (fun w : State => factor a t • w) hv
  simp only [recover] at he
  exact congrFun he i

theorem unique (ha : a.Valid) (η χ : ℝ) : ∃! A, CarrierPair a η χ A :=
  ⟨evolve a η χ,is_pair ha η χ,fun _ h => pair_eq ha h⟩

lemma vanishes (ha : a.Valid) (h : CarrierPair a η χ A) {X : Space}
    (hx : ‖Cwave a η .plus X‖^2 + ‖Cwave a η .minus X‖^2 = 0) :
    ∀ i t, A i t X = 0 := by
  have hz : initial a η X = 0 := by
    ext1 i
    have h₁ := sq_nonneg ‖Cwave a η .plus X‖
    have h₂ := sq_nonneg ‖Cwave a η .minus X‖
    change Cwave a η i X = 0
    rw [← norm_eq_zero]
    cases i <;> nlinarith
  intro i t
  rw [pair_eq ha h,evolve,hz]
  have hs := solution_le χ 0 (r_pos ha t).le
  rw [norm_zero] at hs
  rw [norm_eq_zero.mp (le_antisymm hs (norm_nonneg _)),Pi.zero_apply,mul_zero]

end Carrier
end DelayedHopf
