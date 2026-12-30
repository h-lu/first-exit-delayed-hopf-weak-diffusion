module

public import HopfSolutions.Proof.Blowup

/-! Continuity of reciprocal blow-up time across the axes and of the input fields. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Clock


section
variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {P Q : X → ℝ}
    (hp : Continuous P) (hq : Continuous Q) (hp' : ∀ x, 0 ≤ P x) (hq' : ∀ x, 0 ≤ Q x)

include hp hq hp' hq'

lemma continuous_blowup {x : X} (hx : 0 < P x + Q x) :
    ContinuousAt (fun y => blowup (P y) (Q y)) x := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let f := fun (y : X) v => kernel (P y) (Q y) v
  let b := (P x + Q x)/2
  have hb : 0 < b := half_pos hx
  have hd : ∀ᶠ y in 𝓝 x, b < P y + Q y :=
    (hp.add hq).continuousAt.eventually (lt_mem_nhds (half_lt_self hx))
  have hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (f y) μ := by
    filter_upwards [hd] with y hy
    exact kernel_meas (hp' y) (hq' y) (hb.trans hy)
  have hbound : ∀ᶠ y in 𝓝 x, ∀ᵐ v ∂μ, ‖f y v‖ ≤ 1/b := by
    filter_upwards [hd] with y hy
    exact (kernel_bound (hp' y) (hq' y) (hb.trans hy)).mono
      (fun v h => h.trans (one_div_le_one_div_of_le hb hy.le))
  have hc : ∀ᵐ v ∂μ, ContinuousAt (fun y => f y v) x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc
      (a := (0:ℝ)) (b := 1))] with v hv
    have hrad : Continuous (fun y => rad (P y) (Q y) v) := by unfold rad; fun_prop
    exact continuousAt_const.div hrad.sqrt.continuousAt
      (Real.sqrt_pos.mpr (rad_pos (hp' x) (hq' x) hx hv)).ne'
  have h := continuousAt_of_dominated (F := f) (bound := fun _ => 1 / b)
    hmeas hbound (integrable_const _) hc
  simp only [blowup,intervalIntegral.integral_of_le zero_le_one]
  exact h.div_const 2

lemma continuous_speed : Continuous fun x => speed (P x) (Q x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases (add_nonneg (hp' x) (hq' x)).eq_or_lt with h|h
  · have hz : speed (P x) (Q x) = 0 := by linarith [speed_bounds (hp' x) (hq' x)]
    rw [ContinuousAt,hz]
    apply squeeze_zero' (g := fun y => 3*(P y + Q y))
    · exact Eventually.of_forall fun y => (mul_nonneg (by norm_num)
        (add_nonneg (hp' y) (hq' y))).trans (speed_bounds (hp' y) (hq' y)).1
    · exact Eventually.of_forall fun y => (speed_bounds (hp' y) (hq' y)).2
    have hh : Tendsto (fun y => 3*(P y + Q y)) (𝓝 x) (𝓝 (3*(P x + Q x))) :=
      (continuous_const.mul (hp.add hq)).continuousAt
    simpa [← h] using hh
  · exact (continuous_blowup hp hq hp' hq' h).inv₀ (positive (hp' x) (hq' x) h).ne'

end

lemma C_cont (a : Data) (η : ℝ) (i : Side) : Continuous (Cwave a η i) := Band.pair_cont _ _ _ _

def S (a : Data) (η : ℝ) (X : Space) :=
  speed (‖Cwave a η .plus X‖^2) (‖Cwave a η .minus X‖^2)

lemma S_cont (a : Data) (η : ℝ) : Continuous (S a η) :=
  continuous_speed ((C_cont a η .plus).norm.pow 2) ((C_cont a η .minus).norm.pow 2)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)

lemma S_bounds (a : Data) (η : ℝ) (X : Space) :
    2*(‖Cwave a η .plus X‖^2 + ‖Cwave a η .minus X‖^2) ≤ S a η X ∧
      S a η X ≤ 3*(‖Cwave a η .plus X‖^2 + ‖Cwave a η .minus X‖^2) :=
  speed_bounds (sq_nonneg _) (sq_nonneg _)

lemma S_nonneg (a : Data) (η : ℝ) (X : Space) : 0 ≤ S a η X :=
  (by positivity : 0 ≤ 2*(‖Cwave a η .plus X‖^2 + ‖Cwave a η .minus X‖^2)).trans
    (S_bounds a η X).1

def value (a : Data) (s : ℝ) := Real.log (2*a.M / s) / (2*a.M)

variable {a : Data} {η : ℝ} {X : Space}

lemma arrival_form (a : Data) (η : ℝ) (X : Space) :
    arrival a η X = if S a η X = 0 then ⊤ else ↑(value a (S a η X)) := by
  have hz : (‖Cwave a η .plus X‖^2 + ‖Cwave a η .minus X‖^2 = 0) ↔ S a η X = 0 := by
    have h := S_bounds a η X
    have := S_nonneg a η X
    constructor <;> intro hx <;>
      linarith [sq_nonneg ‖Cwave a η .plus X‖,sq_nonneg ‖Cwave a η .minus X‖]
  simp only [arrival,hz,value,S,speed,div_inv_eq_mul]

lemma arrival_eq (hs : 0 < S a η X) :
    arrival a η X = ↑(value a (S a η X)) := by
  rw [arrival_form,ite_eq_right hs.ne']

lemma value_le (ha : a.Valid) {s t : ℝ} (hs : 0 < s) :
    value a s ≤ t ↔ 2*a.M / Real.exp (t*(2*a.M)) ≤ s := by
  have hm := mul_pos zero_lt_two ha.M_pos
  rw [value, div_le_iff₀ hm,Real.log_le_iff_le_exp (div_pos hm hs),div_le_iff₀ hs,
    div_le_iff₀ (Real.exp_pos _),mul_comm s]

lemma value_anti (ha : a.Valid) {v w : ℝ} (hv : 0 < v) (hle : v ≤ w) :
    value a w ≤ value a v := by
  have hm := mul_pos zero_lt_two ha.M_pos
  exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos hm (hv.trans_le hle))
    (div_le_div_of_nonneg_left hm.le hv hle)) hm.le

lemma arrival_le (ha : a.Valid) (η t : ℝ) (X : Space) :
    arrival a η X ≤ (t : WithTop ℝ) ↔ 2*a.M / Real.exp (t*(2*a.M)) ≤ S a η X := by
  rcases (S_nonneg a η X).eq_or_lt with h|h
  · rw [arrival_form, ite_eq_left h.symm, ← h]
    have hp := div_pos (mul_pos zero_lt_two ha.M_pos) (Real.exp_pos (t*(2*a.M)))
    simp [hp.not_ge]
  · rw [arrival_eq h,WithTop.coe_le_coe,value_le ha h]

lemma closed_sublevel (ha : a.Valid) (η h : ℝ) : IsClosed (sublevel a η h) := by
  simp only [sublevel,arrival_le ha]
  exact isClosed_le continuous_const (S_cont a η)

end Clock
end DelayedHopf
