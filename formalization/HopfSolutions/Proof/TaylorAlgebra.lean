module

public import HopfSolutions.Proof.TaylorSize

/-! Algebra of exact Taylor coefficients and the derivative after local restriction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Taylor

open Growth

variable {r R h C B K x y : ℝ} {n d k m : ℕ} {t z w : ℂ}
variable {f g : ℝ → ℂ} {F G : ℂ → ℂ} {I : Set ℂ} {u v : ℂ → ℝ → ℂ}


lemma coef_eq (h : f =ᶠ[𝓝 0] g) : coef f = coef g := by
  funext n
  rw [coef,coef,h.iteratedDeriv_eq n]

lemma coef_add (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    coef (fun x => f x + g x) = coef f + coef g := by
  funext n
  change iteratedDeriv n (f + g) 0 / _ = _ / _ + _ / (n.factorial:ℂ)
  rw [iteratedDeriv_add hf.contDiffAt hg.contDiffAt,add_div]

lemma coef_sub (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    coef (fun x => f x - g x) = coef f - coef g := by
  funext n
  change iteratedDeriv n (f - g) 0 / _ = _ / _ - _ / (n.factorial:ℂ)
  rw [iteratedDeriv_sub hf.contDiffAt hg.contDiffAt,sub_div]

lemma coef_const (z : ℂ) : coef (fun _ => z) = flat z := by
  funext d
  rw [coef,iteratedDeriv_const]
  cases d <;> simp [flat]

lemma coef_scale (z : ℂ) (f : ℝ → ℂ) : coef (fun x => z*f x) = z • coef f := by
  funext n
  rw [coef,iteratedDeriv_const_mul_field,Pi.smul_apply,smul_eq_mul,coef,mul_div_assoc]

lemma coef_mul (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    coef (fun x => f x * g x) = Rebuild.times (coef f) (coef g) := by
  funext n
  rw [coef,iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,Finset.sum_div,Rebuild.times]
  apply Finset.sum_congr rfl
  intro d hd
  have he : (n.choose d:ℂ)*d.factorial*(n-d).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hd))
  unfold coef
  have hn (d : ℕ) : (d.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  field_simp [hn]
  linear_combination iteratedDeriv d f 0 * iteratedDeriv (n-d) g 0 * he

lemma coefficient_at (hr : 0 < r)
    (hu : ∀ᶠ s in 𝓝 t, Disk r C (u s) ∧ ∀ x : ℝ, |x| ≤ r/2 →
      HasDerivAt (fun w => u w x) (v s x) s ∧ AnalyticAt ℝ (v s) x) (d : ℕ) :
    HasDerivAt (fun s => coef (u s) d) (coef (v t) d) t := by
  obtain ⟨I,hI,ho,ht⟩ := mem_nhds_iff.mp hu
  exact Motion.coefficient (I := I) (r := r) (C := C) (fun _ hs => hI hs) hr ho ht d

end Taylor
end DelayedHopf
