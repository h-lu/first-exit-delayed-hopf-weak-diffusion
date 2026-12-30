module

public import HopfSolutions.Proof.PositiveMajorant
public import HopfSolutions.Proof.AverageApprox

/-! Radial Picard iterates for complex products. The bounds depend on the real majorant only. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DiskFlow


open Carrier

def radial (v : ℂ) (t : ℝ) := v*(t:ℂ)
def mix (u : State) (i : Side) := u i+2*u i.other
def rhs (u : State) (i : Side) := 2*u i*mix u i

def step (u : State) (f : ℂ → State) (v : ℂ) (i : Side) :=
  u i + ∫ t in (0:ℝ)..1, v * rhs (f (radial v t)) i

def iterate (u : State) (n : ℕ) : ℂ → State :=
  (step u)^[n] (fun _ _ => 0)

lemma zero (u : State) (v : ℂ) (i : Side) : iterate u 0 v i = 0 := rfl

lemma succ (u : State) (n : ℕ) :
    iterate u (n+1) = step u (iterate u n) := Function.iterate_succ_apply' ..

lemma continuous_iterate (n : ℕ) (i : Side) :
    Continuous fun p : State × ℂ => iterate p.1 n p.2 i := by
  induction n generalizing i with
  | zero => simp only [zero]; exact continuous_const
  | succ n ih =>
    simp only [succ,step]
    refine (continuous_apply i |>.comp continuous_fst).add (continuous_unit ?_)
    have hh (j) : Continuous (fun q : (State × ℂ) × ℝ =>
        iterate q.1.1 n (radial q.1.2 q.2) j) :=
      (ih j).comp (show Continuous (fun q : (State × ℂ) × ℝ =>
        (q.1.1,radial q.1.2 q.2)) by unfold radial; fun_prop)
    exact continuous_fst.snd.mul ((continuous_const.mul (hh i)).mul
      ((hh i).add (continuous_const.mul (hh i.other))))

lemma approx_iterate {S : Set ℂ} (hS : IsCompact S) {u : ℂ → State}
    (hu : ∀ i, Approximable S fun z => u z i) (n : ℕ) (i : Side)
    {v : ℂ → ℂ} (hv : Approximable S v) :
    Approximable S (fun z => iterate (u z) n (v z) i) := by
  induction n generalizing i v with
  | zero => exact Approximable.const 0
  | succ n ih =>
    simp only [succ,step]
    apply (hu i).add
    apply Approximable.unit hS
    · have uc : Continuous (fun z : S => u z) :=
        continuous_pi fun j => continuousOn_iff_continuous_domRestrict.mp (hu j).continuousOn
      have vc : Continuous (fun z : S => v z) :=
        continuousOn_iff_continuous_domRestrict.mp hv.continuousOn
      have hh (j) : Continuous (fun q : ℝ × S =>
          iterate (u q.2) n (radial (v q.2) q.1) j) :=
        (continuous_iterate n j).comp ((uc.comp continuous_snd).prodMk
          ((vc.comp continuous_snd).mul (Complex.continuous_ofReal.comp continuous_fst)))
      exact (vc.comp continuous_snd).mul ((continuous_const.mul (hh i)).mul
        ((hh i).add (continuous_const.mul (hh i.other))))
    intro t _
    have hh (j) := ih j (hv.mul (Approximable.const t) hS)
    exact hv.mul (((Approximable.const 2).mul (hh i) hS).mul
      ((hh i).add ((Approximable.const 2).mul (hh i.other) hS)) hS) hS

variable {u : State} {d D t : ℝ} {v : ℂ} {R : Side → ℝ → ℝ}

lemma norm_radial (v : ℂ) (ht : 0 ≤ t) : ‖radial v t‖ = ‖v‖*t := by
  rw [radial,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]

lemma radial_le (v : ℂ) (ht : t ∈ Icc 0 1) : ‖radial v t‖ ≤ ‖v‖ := by
  rw [norm_radial _ ht.1]
  exact mul_le_of_le_one_right (norm_nonneg _) ht.2

lemma mix_le (u : State) (i : Side) : ‖mix u i‖ ≤ ‖u i‖ + 2*‖u i.other‖ := by
  simpa only [mix,norm_mul,Complex.norm_ofNat] using norm_add_le (u i) (2*u i.other)

lemma Major.iterate_le (h : Major u d D R) (n : ℕ) (i : Side) (hv : ‖v‖ ≤ d) :
    ‖iterate u n v i‖ ≤ R i ‖v‖ := by
  induction n generalizing i v with
  | zero => rw [zero,norm_zero]; exact h.nonneg _ _
  | succ n ih =>
    rw [succ,step,h.integral i ⟨norm_nonneg _,hv⟩]
    refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · refine Eventually.of_forall fun t ht => ?_
      have hh (j) : ‖iterate u n (radial v t) j‖ ≤ R j (‖v‖*t) := by
        rw [← norm_radial _ ht.1.le]
        exact ih j ((radial_le v ⟨ht.1.le,ht.2⟩).trans hv)
      rw [rhs,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,rise]
      have he := mix_le (iterate u n (radial v t)) i
      refine mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left (hh i) zero_le_two)
        (he.trans (add_le_add (hh i) (mul_le_mul_of_nonneg_left (hh _) zero_le_two)))
        (norm_nonneg _) (mul_nonneg zero_le_two (h.nonneg ..))) (norm_nonneg _)
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    have hh (j) : ContinuousOn (fun t => R j (‖v‖*t)) (Icc (0:ℝ) 1) :=
      (h.cont j).comp (by fun_prop) (fun t ht =>
        (mul_le_of_le_one_right (norm_nonneg _) ht.2).trans hv)
    exact continuousOn_const.mul ((continuousOn_const.mul (hh i)).mul
      ((hh i).add (continuousOn_const.mul (hh i.other))))

end DiskFlow
end DelayedHopf
