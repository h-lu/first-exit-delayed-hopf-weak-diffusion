module

public import HopfSolutions.Proof.TangentScale

/-! A slowly increasing exponential for the integral error bound. Its value controls all time polynomials used below. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open Contour DiskFlow
variable {a : Data} {η B e R l : ℝ} {t : ℂ}

def rate (a : Data) := min (1/(2*cutDepth a)) (a.M*(1-a.p*a.q)/2)
def pace (a : Data) (t : ℂ) := Real.exp (rate a*t.re)
def top (a : Data) (B : ℝ) := Real.exp (rate a * B)
def profile (a : Data) (B : ℝ) := Real.exp (a.M * B)
def duration (a : Data) (B : ℝ) := (1+B+2/rate a)*top a B
def control (a : Data) (R : ℝ) (t : ℂ) := R*Real.exp (R*pace a t)
def largest (a : Data) (B R : ℝ) := R*Real.exp (R*top a B)

lemma rate_pos (ha : a.Valid) : 0 < rate a := by
  have := cutDepth_pos ha
  exact lt_min (by positivity) (half_pos (mul_pos ha.M_pos (pq_margin ha)))

lemma pace_pos (a : Data) (t : ℂ) : 0 < pace a t := Real.exp_pos _
lemma top_pos (a : Data) (B : ℝ) : 0 < top a B := Real.exp_pos _
lemma profile_pos (a : Data) (B : ℝ) : 0 < profile a B := Real.exp_pos _
lemma duration_pos (ha : a.Valid) (hb : 0 < B) : 0 < duration a B := by
  have := rate_pos ha
  have := top_pos a B
  unfold duration
  positivity

lemma min_control (a : Data) (hr : 0 ≤ R) (t : ℂ) : R ≤ control a R t :=
  le_mul_of_one_le_right hr (Real.one_le_exp (mul_nonneg hr (pace_pos ..).le))

lemma control_pos (a : Data) (hr : 0 < R) (t : ℂ) : 0 < control a R t :=
  hr.trans_le (min_control a hr.le t)

lemma pace_le (ha : a.Valid) (ht : t ∈ region a η B e) : pace a t ≤ top a B :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (width_re ha ht) (rate_pos ha).le)

lemma control_le (ha : a.Valid) (hr : 0 ≤ R) (ht : t ∈ region a η B e) :
    control a R t ≤ largest a B R :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (pace_le ha ht) hr)) hr

lemma pace_lower (ha : a.Valid) (he : η ∈ Ioc 0 1) (ht : t ∈ region a η B e) :
    Real.sqrt η ≤ pace a t := by
  have hp := rate_pos ha
  have hg := cutDepth_pos ha
  have hn : 0 ≤ L η := by rw [L_eq,neg_nonneg]; exact Real.log_nonpos he.1.le he.2
  have h₁ := (le_div_iff₀ (mul_pos zero_lt_two hg)).mp
    (show rate a ≤ 1/(2*cutDepth a) from min_le_left ..)
  have h₂ := mul_le_mul_of_nonneg_left ht.1 hp.le
  unfold cut at h₂
  apply Real.sqrt_le_iff.mpr
  refine ⟨(pace_pos ..).le,?_⟩
  rw [pace,sq,← Real.exp_add,← Real.log_le_iff_le_exp he.1,← neg_neg (Real.log η),
    ← L_eq]
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hn]

lemma pace_weight (ha : a.Valid) (hb : 0 < B) (ht : t ∈ region a η B e) :
    W a t ≤ profile a B * (pace a t)^2 := by
  have hp := rate_pos ha
  have hw := mul_le_mul_of_nonneg_left (bounds ha ht).2.1 ha.M_pos.le
  have hh := mul_le_mul_of_nonneg_right
    (show rate a ≤ a.M*(1-a.p*a.q)/2 from min_le_right ..)
    (sub_nonneg.mpr (width_re ha ht))
  rw [W,profile,pace,sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  unfold phase at hw
  linarith only [hw,hh,mul_pos hp hb]

lemma pace_length (ha : a.Valid) (hb : 0 < B) (ht : t ∈ region a η B e) :
    (1+‖t‖)*pace a t ≤ duration a B := by
  have hp := rate_pos ha
  have h₁ := Real.add_one_le_exp (rate a * (B-t.re))
  rw [mul_sub,Real.exp_sub,← top,← pace,le_div_iff₀ (pace_pos ..)] at h₁
  have h₂ : (B-t.re)*pace a t ≤ top a B/rate a := by
    rw [le_div_iff₀ hp]
    linarith only [h₁,pace_pos a t]
  refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl (norm_le ha hb ht))
    (pace_pos a t).le).trans ?_
  unfold duration
  rw [add_mul (1+B),div_mul_eq_mul_div,mul_div_assoc]
  linarith only [h₂,mul_le_mul_of_nonneg_left (pace_le ha ht)
    (show 0 ≤ 1+B by positivity)]


def order (a : Data) := ⌈a.M*cutDepth a⌉₊

lemma W_floor (ha : a.Valid) (he : η ∈ Ioc 0 1) (ht : t ∈ region a η B e) :
    η^order a ≤ W a t := by
  have h := (Nat.le_ceil (a.M*cutDepth a))
  have hp : 0 ≤ L η := by rw [L_eq,neg_nonneg]; exact Real.log_nonpos he.1.le he.2
  have hx := mul_le_mul_of_nonneg_left (ht.1.trans (bounds ha ht).1) ha.M_pos.le
  unfold cut phase at hx
  have hy : -((order a:ℝ)*L η) ≤ a.M*(t.re+a.p*|t.im|) := by
    unfold order
    linarith only [mul_le_mul_of_nonneg_right h hp,hx]
  apply le_trans _ (Real.exp_le_exp.mpr hy)
  rw [L_eq,mul_neg,neg_neg,Real.exp_nat_mul,Real.exp_log he.1]

lemma control_small (a : Data) (B R : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), η*largest a B R ≤ 1 := by
  have h : Tendsto (fun η => η*largest a B R) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using eta_tendsto.mul_const (largest a B R)
  exact h.eventually (ge_mem_nhds zero_lt_one)

lemma pace_cont (a : Data) : Continuous (pace a) := by unfold pace; fun_prop
lemma control_cont (a : Data) (R : ℝ) : Continuous (control a R) := by
  unfold control pace
  fun_prop

lemma control_deriv (a : Data) (R : ℝ) (t : ℂ) (l : ℝ) :
    HasDerivAt (fun w => -control a R (back t 0 w))
      (R*rate a*(control a R (back t 0 l)*pace a (back t 0 l))) l := by
  simp only [control,pace,back_re]
  convert ((((((hasDerivAt_id' l).const_sub t.re).const_mul (rate a)).exp.const_mul R).exp.const_mul
    R).neg) using 1
  ring

lemma integral_control (ha : a.Valid) (hr : 0 < R) (t : ℂ) (l : ℝ) :
    (∫ w in (0:ℝ)..l, control a R (back t 0 w)*pace a (back t 0 w)) ≤
      control a R t / (R*rate a) := by
  rw [le_div_iff₀ (mul_pos hr (rate_pos ha)),mul_comm,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => control_deriv a R t w)]
  · rw [show back t 0 0 = t by simp [back]]
    linarith only [control_pos a hr (back t 0 l)]
  apply Continuous.intervalIntegrable
  unfold control pace back
  fun_prop

@[simp] lemma pace_conj (a : Data) (t : ℂ) : pace a (conj t) = pace a t := rfl
@[simp] lemma control_conj (a : Data) (R : ℝ) (t : ℂ) :
    control a R (conj t) = control a R t := rfl

end Late
end DelayedHopf
