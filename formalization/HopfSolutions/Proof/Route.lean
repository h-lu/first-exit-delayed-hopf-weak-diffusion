module

public import HopfSolutions.Proof.Lengths

/-! A common domain for both legs, with a Volterra integral tested against nonnegative majorants. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {b e η ω : ℝ} {z : ℂ}

def weight (a : Data) (η ω : ℝ) (z w : ℂ) := Real.exp ((G a ω z-G a ω w)/eps η)

lemma weight_pos (a : Data) (η ω : ℝ) (z w : ℂ) : 0 < weight a η ω z w := Real.exp_pos _

lemma weight_cont (a : Data) (η ω : ℝ) (z : ℂ) : Continuous (weight a η ω z) := by
  unfold weight G U V
  fun_prop

lemma F_cont (a : Data) (η b : ℝ) : Continuous (F a η b) := by
  unfold F scale exponent φ r deltaNu nu
  fun_prop

lemma weight_steps (a : Data) (η ω : ℝ) (z w v : ℂ) :
    weight a η ω z v = weight a η ω z w * weight a η ω w v := by
  rw [weight,weight,weight,← Real.exp_add,← add_div,sub_add_sub_cancel]

lemma along_norm {α : ℝ} (hα : |α| ≤ 1) : ‖along α‖ ≤ 2 := by
  refine (norm_sub_le ..).trans ?_
  rw [norm_one,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs]
  linarith

structure Route (a : Data) (b e ω : ℝ) (z : ℂ) where
  α : ℝ
  γ : ℝ
  β : ℝ
  top : z ∈ wedge a b e
  tilt : Tilt a α γ
  residual : V ω z = α*U a ω z + γ
  step : ∀ t ∈ Icc 0 (reach z), back z α t ∈ wedge a b e
  slope : |β| ≤ ell a b
  start : let w := back z α (reach z)
          back w β (w.re+a.T) = -(a.T:ℂ)
  leg : let w := back z α (reach z)
        ∀ t ∈ Icc 0 (w.re+a.T), back w β t ∈ wedge a b e

lemma route (ha : a.Valid) (hb : Apex a b) (hz : z ∈ wedge a b e) (ω : ℝ) :
    Nonempty (Route a b e ω z) := by
  obtain ⟨α,γ,h,hv⟩ := tilt_exists ha (U a ω z) (V ω z)
  have hi {l : ℝ} := reach_mem (l := l) ha hb hz (α := α) (by rw [abs_of_nonneg h.lo]; exact h.hi)
  obtain ⟨β,hs,ht,hu⟩ := entry_slope ha hb
    (hi (l := reach z) ⟨reach_nonneg _,le_rfl⟩)
  exact ⟨⟨α,γ,β,hz,h,hv,fun _ => hi,hs,ht,hu⟩⟩

namespace Route
variable (p : Route a b e ω z)

def w := back z p.α (reach z)
def dist := p.w.re+a.T
lemma wall : p.w ∈ wedge a b e := p.step _ ⟨reach_nonneg _,le_rfl⟩
lemma left : p.w.re ≤ -1 := reach_left _ _
lemma nonneg (ha : a.Valid) (hb : Apex a b) : 0 ≤ p.dist := by
  unfold dist
  linarith [(wedge_time ha hb p.wall).1]

def test (f : ℂ → ℝ) := length z p.α (reach z) f + length p.w p.β p.dist f

lemma test_pos (ha : a.Valid) (hb : Apex a b) {f : ℂ → ℝ} (h : ∀ v, 0 ≤ f v) :
    0 ≤ p.test f :=
  add_nonneg (length_nonneg (reach_nonneg _) h) (length_nonneg (p.nonneg ha hb) h)

lemma test_mul (c : ℝ) (f : ℂ → ℝ) : p.test (fun v => c*f v) = c * p.test f := by
  rw [test,length_mul,length_mul,test,mul_add]

lemma test_add {f g : ℂ → ℝ} (h : Continuous f) (h' : Continuous g) :
    p.test (fun v => f v+g v) = p.test f+p.test g := by
  rw [test,length_add h h',length_add h h',test,test]
  ring

def plain (η : ℝ) := p.test (weight a η ω z)
def charged (η : ℝ) := p.test (fun v => weight a η ω z v * F a η b v)

lemma entry (ha : a.Valid) (he : 0 < η) (hb : Apex a b) (ho : ω ≤ 1) :
    length p.w p.β p.dist (weight a η ω z) ≤ weight a η ω z p.w * (2*eps η) := by
  have hd := eps_pos he
  apply exponential_length (p.nonneg ha hb) (by positivity)
    (weight_pos _ _ _ _ _).le (weight_cont ..)
  intro t ht
  rw [weight_steps a η ω z p.w]
  apply mul_le_mul_of_nonneg_left _ (weight_pos ..).le
  apply Real.exp_le_exp.mpr
  rw [show -t/(2*eps η) = -(t/2)/eps η by ring]
  exact div_le_div_of_nonneg_right (entry_gain ha hb p.wall p.left p.slope ho ht.1) hd.le

end Route

end Contour
end DelayedHopf
