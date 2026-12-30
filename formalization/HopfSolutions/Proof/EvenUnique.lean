module

public import HopfSolutions.Proof.EvenHomogeneous

/-! Vanishing of homogeneous solutions before the singular endpoint. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {w h k : ℂ} {A C U V U' V' : Spectrum} {x : ℝ}

lemma cumulative_nonpos (hw : w ∈ zone) (hn : ‖w‖ = 1)
    (s : System w 0 0 U V) (hx : x ∈ Below) : cumulative U V x ≤ 0 := by
  let F := fun t => (1-t)^4*cumulative U V t
  have hc : ContinuousOn (total U V) Below := s.u.norm.add s.v.norm
  have ha : ContinuousOn (cumulative U V) (Icc 0 x) := by
    have hi := intervalIntegral.continuousOn_primitive_interval'
      (below_int hc hx) (a := 0) (by rw [uIcc_of_le hx.1]; exact ⟨le_rfl,hx.1⟩)
    rwa [uIcc_of_le hx.1] at hi
  have hf : ContinuousOn F (Icc 0 x) :=
    (show Continuous (fun t : ℝ => (1-t)^4) by fun_prop).continuousOn.mul ha
  have hd (t : ℝ) (ht : t ∈ interior (Icc 0 x)) :
      DifferentiableAt ℝ F t ∧ deriv F t ≤ 0 := by
    rw [interior_Icc] at ht
    have h : t ∈ Interior := ⟨ht.1,ht.2.trans hx.2⟩
    have hm : HasDerivAt (cumulative U V) (total U V t) t := below_deriv hc h
    have he : HasDerivAt F ((1-t)^3*((1-t)*total U V t-4*cumulative U V t)) t := by
      convert (((hasDerivAt_id' t).const_sub 1).pow 4).mul hm using 1
      simp only [Pi.pow_apply]
      ring
    exact ⟨he.differentiableAt,he.deriv.trans_le (mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (sub_nonneg.mpr h.2.le) _) (sub_nonpos.mpr (homogeneous_bound hw hn s h)))⟩
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc 0 x) hf
    (fun t ht => (hd t ht).1.differentiableWithinAt) (fun t ht => (hd t ht).2)
  have ht := hm ⟨le_rfl,hx.1⟩ ⟨hx.1,le_rfl⟩ hx.1
  rw [show F 0 = 0 by simp [F,cumulative]] at ht
  exact nonpos_of_mul_nonpos_right ht (pow_pos (sub_pos.mpr hx.2) _)

lemma homogeneous_zero (hw : w ∈ zone) (hn : ‖w‖ = 1) (s : System w 0 0 U V)
    (hx : x ∈ Below) : U x = 0 ∧ V x = 0 := by
  have hh (t : ℝ) (ht : t ∈ Interior) : total U V t = 0 := by
    apply le_antisymm _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    exact nonpos_of_mul_nonpos_right ((homogeneous_bound hw hn s ht).trans
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (cumulative_nonpos hw hn s (Ioo_subset_Ico_self ht)))) (sub_pos.mpr ht.2)
  have he : total U V x = 0 := by
    rcases eq_or_lt_of_le hx.1 with rfl|hp
    · have hc : ContinuousOn (total U V) Below := s.u.norm.add s.v.norm
      have hl : 𝓝[>] (0:ℝ) ≤ 𝓝[Below] 0 :=
        le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
          (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Ico_self))
      exact tendsto_nhds_unique_of_eventuallyEq ((hc _ hx).tendsto.mono_left hl)
        tendsto_const_nhds ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).mono hh)
    exact hh x ⟨hp,hx.2⟩
  unfold total at he
  exact ⟨norm_le_zero_iff.mp (by linarith only [he,norm_nonneg (V x)]),
    norm_le_zero_iff.mp (by linarith only [he,norm_nonneg (U x)])⟩

lemma System.unique (s : System w h k U V) (t : System w h k U' V')
    (hw : w ∈ zone) (hn : ‖w‖ = 1) : EqOn U U' Below ∧ EqOn V V' Below :=
  ⟨fun _ hx => sub_eq_zero.mp (homogeneous_zero hw hn (s.diff t hw) hx).1,
    fun _ hx => sub_eq_zero.mp (homogeneous_zero hw hn (s.diff t hw) hx).2⟩

lemma even_unique (hw : w ∈ zone) (hn : ‖w‖ = 1) (hodd : OddSystem w A C)
    (s : EvenSystem w h k A C U V) (t : EvenSystem w h k A C U' V') :
    EqOn U U' Below ∧ EqOn V V' Below := by
  have he := kernels hw hn hodd
  exact ((system_iff hw he).mp s).unique ((system_iff hw he).mp t) hw hn

end EvenFlow
end DelayedHopf
