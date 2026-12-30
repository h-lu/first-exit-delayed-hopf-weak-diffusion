module

public import HopfSolutions.Proof.TriangleRay
public import HopfSolutions.Proof.FiberCover

/-! Continuous propagation on a characteristic, including the two zero-mode slopes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Tracks

open Passage Cells

variable {a : Data} {x y s r k c L M C D : ℝ} {v q z : ℂ} {f g : ℂ → ℂ}

def wall (a : Data) (x y : ℝ) := {z ∈ triangle a x y | z.re = x}

lemma foot (hv : Slope a v) (hz : z ∈ triangle a x y) : along z v x ∈ wall a x y :=
  ⟨hv.back hz ⟨le_rfl,hz.1⟩,hv.re ..⟩

def kernel (q : ℂ) (s r : ℝ) := Complex.exp (-q*((s-r:ℝ):ℂ))

lemma kernel_norm (q : ℂ) (s r : ℝ) :
    ‖kernel q s r‖ = Real.exp (-q.re*(s-r)) := by simp [kernel,Complex.norm_exp]

lemma kernel_bound (hq : 0 ≤ q.re) (h : r ≤ s) : ‖kernel q s r‖ ≤ 1 := by
  rw [kernel_norm,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (sub_nonneg.mpr h)

def loadTerm (v q : ℂ) (f : ℂ → ℂ) (z : ℂ) (r : ℝ) :=
  kernel q z.re r * f (along z v r)

def drive (x : ℝ) (v q : ℂ) (f : ℂ → ℂ) (z : ℂ) :=
  ∫ r in x..z.re, loadTerm v q f z r

def out (x : ℝ) (v q : ℂ) (g f : ℂ → ℂ) (z : ℂ) :=
  kernel q z.re x * g (along z v x) + drive x v q f z

lemma load_cont (hv : Slope a v) (hz : z ∈ triangle a x y)
    (hf : ContinuousOn f (triangle a x y)) (q : ℂ) :
    ContinuousOn (loadTerm v q f z) (Icc x z.re) :=
  (show Continuous fun r => kernel q z.re r by unfold kernel; fun_prop).continuousOn.mul
    (hf.comp (by unfold along; fun_prop) (fun _ => hv.back hz))

lemma load_int (hv : Slope a v) (hz : z ∈ triangle a x y)
    (hf : ContinuousOn f (triangle a x y)) (q : ℂ) :
    IntervalIntegrable (loadTerm v q f z) volume x z.re :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hz.1]; exact load_cont hv hz hf q)

lemma drive_cont (ha : a.Valid) (hv : Slope a v) (q : ℂ)
    (hf : ContinuousOn f (triangle a x y)) :
    ContinuousOn (drive x v q f) (triangle a x y) := by
  let H (z : ℂ) (t : ℝ) := loadTerm v q f z (x+(z.re-x)*t)
  have hu (z : ℂ) : drive x v q f z =
      (z.re-x) • ∫ t in Ioc (0:ℝ) 1, H z t := by
    simpa only [intervalIntegral.integral_of_le zero_le_one,H,mul_zero,add_zero,mul_one,
      add_sub_cancel,drive] using
        (intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) (loadTerm v q f z) (z.re-x) x).symm
  have hr {z : ℂ} (hz : z ∈ triangle a x y) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
      x+(z.re-x)*t ∈ Icc x z.re :=
    ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hz.1) ht.1.le),
      by linarith [mul_le_of_le_one_right (sub_nonneg.mpr hz.1) ht.2]⟩
  obtain ⟨C,hC⟩ := (compact_triangle ha x y).exists_bound_of_continuousOn hf
  let b := Real.exp (|q.re| *(y-x))*C
  have hb (z) (hz : z ∈ triangle a x y) (t) (ht : t ∈ Ioc (0:ℝ) 1) : ‖H z t‖ ≤ b := by
    unfold H loadTerm
    rw [norm_mul,kernel_norm]
    have hh := hr hz ht
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hC _ (hv.back hz hh)) (norm_nonneg _) (Real.exp_pos _).le
    exact mul_le_mul (neg_le_abs _) (sub_le_sub hz.2.1 hh.1) (sub_nonneg.mpr hh.2) (abs_nonneg _)
  rw [funext hu]
  refine (Complex.continuous_re.sub continuous_const).continuousOn.smul
    (continuousOn_of_dominated (F := H) (bound := fun _ => b) ?_ (fun z hz =>
      (ae_restrict_mem measurableSet_Ioc).mono (hb z hz)) (integrable_const b) ?_)
  · intro z hz
    exact ((load_cont hv hz hf q).comp (by fun_prop) (fun _ => hr hz)).aestronglyMeasurable
      measurableSet_Ioc
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  unfold H loadTerm
  exact ContinuousOn.mul (by unfold kernel; fun_prop)
    (hf.comp (by unfold along; fun_prop) (fun z hz => hv.back hz (hr hz ht)))

lemma out_cont (ha : a.Valid) (hv : Slope a v) (q : ℂ) (hg : ContinuousOn g (wall a x y))
    (hf : ContinuousOn f (triangle a x y)) : ContinuousOn (out x v q g f) (triangle a x y) :=
  ContinuousOn.add (ContinuousOn.mul (by unfold kernel; fun_prop)
    (hg.comp (by unfold along; fun_prop) (fun _ => foot hv))) (drive_cont ha hv q hf)

end Tracks
end DelayedHopf
