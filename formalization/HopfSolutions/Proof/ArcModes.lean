module

public import HopfSolutions.Proof.Convolution

/-! The ℓ¹ algebra used by the inverse equations. The product is the frozen discrete convolution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


open Wiener
variable {u v : Modes} {n : ℤ}

def atMode (n : ℤ) : Modes →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 n

@[simp] lemma atMode_apply (n : ℤ) (u : Modes) : atMode n u = u n := rfl
lemma summed (u : Modes) : Summable (u : ℤ → ℂ) := (lp.memℓp u).summable_of_one
lemma mass (u : Modes) : HasSum (fun i => ‖u i‖) ‖u‖ := by
  simpa using lp.hasSum_norm (by simp) u
lemma norm_eq (u : Modes) : ‖u‖ = ∑' n, ‖u n‖ := (mass u).tsum_eq.symm
lemma coord (u : Modes) (n : ℤ) : ‖u n‖ ≤ ‖u‖ := lp.norm_apply_le_norm one_ne_zero u n

def pack {f : ℤ → ℂ} (h : Summable f) : Modes :=
  ⟨f,(memℓp_gen_iff (by simp : 0 < (1:ENNReal).toReal)).mpr (by simpa using h.norm)⟩

lemma ext (h : ∀ i, u i = v i) : u = v := lp.ext (funext h)
@[simp] lemma zero_apply (i : ℤ) : (0 : Modes) i = 0 := rfl
@[simp] lemma add_apply (u v : Modes) (i : ℤ) : (u+v) i = u i+v i := rfl
@[simp] lemma sub_apply (u v : Modes) (i : ℤ) : (u-v) i = u i-v i := rfl
@[simp] lemma neg_apply (u : Modes) (i : ℤ) : (-u) i = -u i := rfl
@[simp] lemma smul_apply (c : ℂ) (u : Modes) (i : ℤ) : (c • u) i = c*u i := rfl
@[simp] lemma rsmul_apply (c : ℝ) (u : Modes) (i : ℤ) : (c • u) i = c*u i := rfl

lemma norm_le_of_sum {b : ℤ → ℝ} {C : ℝ} (hb : HasSum b C)
    (h : ∀ n, ‖u n‖ ≤ b n) : ‖u‖ ≤ C :=
  hasSum_le h (mass u) hb

def mult (u v : Modes) := pack (conv_summable (summed u) (summed v))

lemma mult_apply (u v : Modes) (i : ℤ) : mult u v i = conv u v i := rfl

lemma mult_comm (u v : Modes) : mult u v = mult v u :=
  lp.ext (DiscreteConvolution.addRingConvolution_comm ..)

lemma mult_norm (u v : Modes) : ‖mult u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hb := mass u
  have hc := mass v
  have hv := major_sum hb.summable hc.summable
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  rw [hb.tsum_eq,hc.tsum_eq] at hv
  apply norm_le_of_sum hv
  intro n
  simpa only [mult_apply,one_mul] using conv_major (w := fun _ => 1) (summed u) (summed v)
    hb.summable hc.summable (fun _ => zero_le_one) (fun _ _ => by simp)
    (fun _ => by simp) (fun _ => by simp) n

lemma mult_sum (u v : Modes) (n : ℤ) :
    HasSum (fun p : Fiber n => u p.val.1*v p.val.2) (mult u v n) := by
  rw [mult_apply,conv_fiber]
  exact ((prod_summable (summed u) (summed v)).subtype _).hasSum

lemma mult_add (u v w : Modes) : mult u (v+w) = mult u v + mult u w := by
  apply ext
  intro n
  exact (mult_sum u (v+w) n).unique (by simpa only [add_apply,mul_add] using (mult_sum u v n).add (mult_sum u w n))

lemma mult_smul (u : Modes) (c : ℂ) (v : Modes) : mult u (c • v) = c • mult u v := by
  apply ext
  intro n
  exact (mult_sum u (c • v) n).unique (by simpa only [smul_apply,mul_left_comm] using (mult_sum u v n).mul_left c)

def mul : Modes →L[ℂ] Modes →L[ℂ] Modes :=
  (LinearMap.mk₂ ℂ mult (fun u v w => by rw [mult_comm,mult_add,mult_comm w u,mult_comm w v])
    (fun c u v => by rw [mult_comm,mult_smul,mult_comm]) mult_add
    (fun c u v => mult_smul u c v)).mkContinuous₂ 1 (fun u v => by
      rw [one_mul]
      exact mult_norm u v)

lemma mul_apply (u v : Modes) (i : ℤ) : mul u v i = conv u v i := rfl
lemma mul_comm' (u v : Modes) : mul u v = mul v u := mult_comm u v
lemma mul_norm (u v : Modes) : ‖mul u v‖ ≤ ‖u‖ * ‖v‖ := mult_norm u v

end Arc
end DelayedHopf
