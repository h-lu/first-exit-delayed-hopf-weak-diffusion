module

public import HopfSolutions.Proof.RayContract

/-! Integrated products and the uniform error estimate used to recover the wave factors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DiskFlow


open Carrier

variable {u : State} {d D M E B : ℝ} {v : ℂ} {f g : ℂ → State}

def action (f : ℂ → State) (v : ℂ) (i : Side) :=
  ∫ t in (0:ℝ)..1, v*mix (f (radial v t)) i

def approx (u : State) (n : ℕ) (v : ℂ) (i : Side) := action (iterate u n) v i

lemma continuous_approx (n : ℕ) (i : Side) :
    Continuous (fun p : State × ℂ => approx p.1 n p.2 i) := by
  apply continuous_unit
  have hh (j) : Continuous (fun q : (State × ℂ) × ℝ =>
      iterate q.1.1 n (radial q.1.2 q.2) j) :=
    (continuous_iterate n j).comp (show Continuous (fun q : (State × ℂ) × ℝ =>
      (q.1.1,radial q.1.2 q.2)) by unfold radial; fun_prop)
  exact continuous_fst.snd.mul ((hh i).add (continuous_const.mul (hh i.other)))

lemma approx_action {S : Set ℂ} (hS : IsCompact S) {u : ℂ → State}
    (hu : ∀ i, Approximable S fun z => u z i) (n : ℕ) (i : Side)
    {v : ℂ → ℂ} (hv : Approximable S v) :
    Approximable S (fun z => approx (u z) n (v z) i) := by
  apply Approximable.unit hS
  · have uc : Continuous (fun z : S => u z) :=
      continuous_pi fun j => continuousOn_iff_continuous_domRestrict.mp (hu j).continuousOn
    have vc : Continuous (fun z : S => v z) :=
      continuousOn_iff_continuous_domRestrict.mp hv.continuousOn
    have hh (j) : Continuous (fun q : ℝ × S =>
        iterate (u q.2) n (radial (v q.2) q.1) j) :=
      (continuous_iterate n j).comp ((uc.comp continuous_snd).prodMk
        ((vc.comp continuous_snd).mul (Complex.continuous_ofReal.comp continuous_fst)))
    exact (vc.comp continuous_snd).mul ((hh i).add (continuous_const.mul (hh i.other)))
  intro t _
  have hh (j) := approx_iterate hS hu n j (hv.mul (Approximable.const t) hS)
  exact hv.mul ((hh i).add ((Approximable.const 2).mul (hh i.other) hS)) hS

lemma act_integrable (hf : Regular d f) (hv : ‖v‖ ≤ d) (i : Side) :
    IntervalIntegrable (fun t => v * mix (f (radial v t)) i) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  have hh (j) : ContinuousOn (fun t => f (radial v t) j) (Icc (0:ℝ) 1) := by
    apply (hf j).comp (show ContinuousOn (radial v) _ by unfold radial; fun_prop)
    intro t ht
    simpa [Metric.mem_closedBall] using (radial_le v ht).trans hv
  exact continuousOn_const.mul ((hh i).add (continuousOn_const.mul (hh i.other)))

lemma action_bound (hf : RadialBound d M f) (hv : ‖v‖ ≤ d) (i : Side) :
    ‖action f v i‖ ≤ ‖v‖*(3*M) := by
  simpa only [action,sub_zero,abs_one,mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (C := ‖v‖*(3*M))
    (f := fun t => v*mix (f (radial v t)) i) (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (mix_bound (hf _ ((radial_le v ⟨ht.1.le,ht.2⟩).trans hv)) i) (norm_nonneg _))

def ratio (M B : ℝ) := B * (3*(2*M*Real.exp (24*M*B)))

lemma action_error {n : ℕ} (h : Close d M (2*M*(1/2:ℝ)^n) f g)
    (hf : Regular d f) (hg : Regular d g) (hM : 0 ≤ M)
    (hv : ‖v‖ ≤ d) (hd : d ≤ B) (i : Side) :
    dist (action f v i) (action g v i) ≤ ratio M B*(1/2:ℝ)^n := by
  have hb := (norm_nonneg _).trans (hv.trans hd)
  rw [dist_eq_norm,action,action,← intervalIntegral.integral_sub
    (act_integrable hf hv i) (act_integrable hg hv i)]
  have hw := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (C := B * (3 * (2*M*(1/2:ℝ)^n*Real.exp (24*M*B))))
    (f := fun t => v*mix (f (radial v t)) i - v*mix (g (radial v t)) i) (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      rw [← mul_sub,norm_mul]
      have hh := (radial_le v ⟨ht.1.le,ht.2⟩).trans hv
      refine (mul_le_mul (hv.trans hd) (mix_diff (h _ hh) i) (norm_nonneg _) hb).trans ?_
      gcongr
      exact hh.trans hd)
  exact hw.trans_eq (by rw [sub_zero,abs_one,ratio]; ring)

end DiskFlow
end DelayedHopf
