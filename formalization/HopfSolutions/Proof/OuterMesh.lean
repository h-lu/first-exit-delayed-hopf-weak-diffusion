module

public import HopfSolutions.Proof.OuterTube

/-! Selection of a finite mesh using only bounds along the reference solution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Outer

open DiskFlow Slit Carrier Taylor

variable {a : Data} {η χ χ₀ r R K B C D T δ ε s : ℝ} {t z w v : ℂ}
variable {i : Channel} {j : Side} {X : Space} {A : Waves} {W : Space → Factors}
variable {u b : State} {n k : ℕ}

lemma stride_small (v : ℂ) (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ ‖stride v n‖ < δ := by
  have hh : Tendsto (stride v) atTop (𝓝 0) := by
    simpa only [mul_zero] using!
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul v
  exact ((eventually_gt_atTop 0).and (hh.eventually (Metric.ball_mem_nhds _ hδ))).exists.imp
    fun n h => ⟨h.1,by simpa [Metric.mem_ball] using h.2⟩

lemma mesh (p : LogPair u T) (ht : height (squares u) = T⁻¹)
    (hδ : 0 < δ) (h : Tube (squares u) v δ) :
    ∃ (n : ℕ) (D : ℝ), 0 < n ∧ 0 < D ∧ ‖stride v n‖ < δ ∧
      Good (squares u) (stride v n) D n := by
  have he (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : radial v s ∈ slit T := by
    simpa using (clear_iff ht p.pos).mp (h s hs 0 (by simpa using hδ.le))
  let f (s : ℝ) : State := fun i => p.prod i (radial v s)
  have hc : ContinuousOn f (Icc 0 1) := by
    refine continuousOn_pi.mpr fun i s hs => ?_
    have hh : ContinuousAt (p.prod i) (radial v s) := by
      have hd := (p.prod_deriv 0 i (he s hs)).continuousAt
      exact hd.congr (by
        filter_upwards [(open_slit T).mem_nhds (he s hs)] with w hw using p.prod_wave 0 i hw)
    exact (hh.comp (f := radial v) (by unfold radial; fun_prop)).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (height_cont.comp_continuousOn hc)
  let D := 1/(4*(|C|+1))
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨n,hn,hv⟩ := stride_small v (lt_min hδ hD)
  refine ⟨n,D,hn,hD,(lt_min_iff.mp hv).1,?_⟩
  have hi := h.inside hn ((lt_min_iff.mp hv).1.le) ht p.pos
  suffices ∀ k ≤ n, Good (squares u) (stride v n) D k from this n le_rfl
  intro k hk
  induction k with
  | zero => exact fun _ hl => (Nat.not_lt_zero _ hl).elim
  | succ k ih =>
    have hl : k < n := hk
    have hg := ih hl.le
    intro l hlt
    rcases (Nat.le_of_lt_succ hlt).eq_or_lt with rfl|he'
    · obtain ⟨s,hs,hr⟩ := grid hn hl.le v
      rw [(chain p (fun i h' => hi i (h'.trans hl)) hD hg).1,hr]
      have hb : height (f s) ≤ |C|+1 :=
        ((le_abs_self _).trans (hC s hs)).trans (by linarith [le_abs_self C])
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by positivity))
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (add_le_add_left (lt_min_iff.mp hv).2.le D) (by positivity))
      unfold D
      field_simp
      norm_num
    exact hg l he'

lemma exists_mesh (hδ : 0 < δ) (h : Tube (squares u) v δ) :
    ∃ (n : ℕ) (D : ℝ), 0 < n ∧ 0 < D ∧ ‖stride v n‖ < δ ∧
      Good (squares u) (stride v n) D n := by
  rcases (add_nonneg (sq_nonneg ‖u .plus‖) (sq_nonneg ‖u .minus‖)).eq_or_lt with e|e
  · obtain ⟨n,hn,hv⟩ := stride_small v hδ
    refine ⟨n,1,hn,zero_lt_one,hv,fun k _ => ?_⟩
    have he (l : ℕ) : input (squares u) (stride v n) l = squares u := by
      induction l with
      | zero => rfl
      | succ l ih =>
        funext i
        have hi : squares u i = 0 := by
          rw [← norm_eq_zero,norm_squares]
          cases i <;> linarith [sq_nonneg ‖u .plus‖,sq_nonneg ‖u .minus‖]
        simp only [input_succ,ih,hi,zero_mul]
    rw [he,height_vanish e.symm,mul_zero]
    exact zero_lt_one
  obtain ⟨p,_⟩ := constructed e rfl
  exact mesh p (height_sq u) hδ h

end Outer
end DelayedHopf
