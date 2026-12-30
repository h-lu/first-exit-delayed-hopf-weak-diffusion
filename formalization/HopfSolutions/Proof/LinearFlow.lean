module

public import HopfSolutions.Proof.LinearMode
public import HopfSolutions.Proof.Synthesis

/-! Existence, uniqueness and equivalence of the two actual linear solution concepts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


variable {a : Data} {η : ℝ}

lemma linD_bound (ha : a.Valid) (hη : 0 < η) :
    ∃ r : ℤ → ℝ, Summable r ∧ ∀ j, ∀ s ∈ a.window, ‖linD a η s j‖ ≤ r j := by
  let A := a.T + 3
  let B := ‖(eps η : ℂ) * (a.R - Complex.I * a.D)‖
  let K := linBound a η
  have hs : Summable (fun j : ℤ =>
      (A * (K * fhat a j) + B * K * (|(j : ℝ)| ^ 2 * fhat a j)) / eps η +
        fhat a j / η ^ 2) :=
    ((((source_summable ha).mul_left K).mul_left A).add
      ((source_moment ha 2).mul_left (B * K)) |>.div_const (eps η)).add
        ((source_summable ha).div_const _)
  refine ⟨_, hs, fun j s h => ?_⟩
  have he := eps_pos hη
  have hs' : |s| ≤ a.T + 2 :=
    abs_le.mpr ⟨by linarith [h.1], by linarith [h.2, ha.p_lt_one, ha.T_pos]⟩
  have hz : ‖(s : ℂ) - zeta a η j‖ ≤ A + B * |(j : ℝ)| ^ 2 := by
    rw [linear_exponent ha]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
      dsimp [A]
      linarith
    · rw [norm_mul, norm_pow, Complex.norm_intCast]
  unfold linD
  apply norm_add_le_of_le
  · rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg he.le]
    calc
      _ ≤ (A + B * |(j : ℝ)| ^ 2) / eps η * (K * fhat a j) := by
        apply mul_le_mul (div_le_div_of_nonneg_right hz he.le) (lin_bound ha hη j h)
          (norm_nonneg _) (div_nonneg ((norm_nonneg _).trans hz) he.le)
      _ = _ := by ring
  · rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (ha.fhat_pos j).le (sq_nonneg _))]

def linearField (a : Data) (η : ℝ) : Trajectory := fun s => synth (lin a η s)

lemma linear_mild (ha : a.Valid) (hη : 0 < η) : Mild a η 0 (linearField a η) := by
  have hc : ContinuousOn (linearField a η) a.window :=
    synth_cont (fun j s _ => (lin_deriv a η s j).continuousAt.continuousWithinAt)
      ((source_summable ha).mul_left (linBound a η)) (fun j _ h => lin_bound ha hη j h)
  refine ⟨hc, by simp [linearField, synth], fun s hs j => ⟨drive_integrable hc _ _ hs j, ?_⟩⟩
  rw [← lin_drive hη]
  exact congrFun (synth_coeff (lin_summable ha hη hs)) j

lemma Mild.linear_eq (ha : a.Valid) (hη : 0 < η) {u : Trajectory} (hu : Mild a η 0 u) :
    EqOn u (linearField a η) a.window :=
  fun _ hs => synth_recover (hu.linear hη hs) (lin_summable ha hη hs)

lemma linear_physical (ha : a.Valid) (hη : 0 < η) : Physical a η 0 (linearField a η) := by
  obtain ⟨r,hr,hdr⟩ := linD_bound ha hη
  have hm := linear_mild ha hη
  refine ⟨hm.1, hm.2.1, fun s hs => ?_⟩
  have hsc := mem_Icc_of_Ioo hs
  have hc := lin_summable ha hη hsc
  have hg : Summable (grad (lin a η s)) := by
    apply Summable.of_norm
    simpa using lin_summable_moment ha hη hsc 1
  have hgg : Summable (grad (grad (lin a η s))) := by
    apply Summable.of_norm
    simpa only [grad_norm, pow_two, mul_assoc] using lin_summable_moment ha hη hsc 2
  have ht := synth_time (d := linD a η) hs hc hr
    (fun j t _ => lin_deriv a η t j) (fun j _ h => hdr j _ (mem_Icc_of_Ioo h))
  have hd : Summable (linD a η s) := hr.of_norm_bounded fun j => hdr j _ hsc
  obtain ⟨h1,h2⟩ := synth_smooth hc hg hgg
  refine ⟨h1, synth (linD a η s), ht, fun x => ?_⟩
  simp only [linearField, h2, zero_mul, add_zero]
  have lhs := (synth_point hd x).mul_left (eps η : ℂ)
  have rhs := (((synth_point hc x).mul_left ((s : ℂ) - Complex.I)).add
    ((synth_point hgg x).mul_left ((eps η : ℂ) * (a.R - Complex.I * a.D)))).add
      ((source_hasSum ha x).mul_left ((η : ℂ) ^ 2))
  refine lhs.unique (rhs.congr_fun fun j => ?_)
  rw [← mul_assoc, lin_ode hη, linear_exponent ha, grad_two]
  ring

/-- Linear well-posedness for every positive sweep scale, including uniqueness
only on the observed window. No asymptotic input is used here. -/
theorem linear_wellPosed (ha : a.Valid) (hη : 0 < η) : WellPosed a η 0 := by
  refine ⟨source_hasSum ha, fun u => ⟨fun hu => ?_, fun h => h.toMild ha hη⟩,
    linearField a η, linear_mild ha hη, fun v hv => (hv.linear_eq ha hη).symm⟩
  have e := hu.linear_eq ha hη
  refine ⟨hu.1, hu.2.1, fun s hs => ?_⟩
  obtain ⟨h2,v,hv,hp⟩ := (linear_physical ha hη).2.2 s hs
  have hs' := e (mem_Icc_of_Ioo hs)
  rw [hs']
  exact ⟨h2,v,hv.congr_of_eventuallyEq (e.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2)),hp⟩

end DelayedHopf
