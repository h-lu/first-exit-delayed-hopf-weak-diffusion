module

public import HopfSolutions.Proof.EvenEquations
import Mathlib.Tactic.Module

/-! Returning to the original representation and taking the one-sided limit. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {w h k : ℂ} {a : Fields} {x : ℝ}

def restore (w : ℂ) (U : Spectrum) : Spectrum := fun x => Arc.phase w x • U x

lemma convTime_phase (w : ℂ) (i j : Side) (U : Spectrum) (x : ℝ) :
    convTime (physicalK w i j) (restore w U) x =
      Arc.phase w x • history false w i j U x := by
  rw [convTime,history,← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro v _
  simp only [feed,link,modK,Bool.false_eq_true,ite_false,physicalK,restore,
    map_smul,_root_.smul_apply,smul_smul,J_phase]
  rw [mul_comm (Arc.phase w v)]

lemma convTime_cross (w : ℂ) (i : Side) (V : Spectrum) (x : ℝ) :
    convTime (cross w i) (restore w V) x =
      (1/2:ℂ) • (Arc.phase w x • history false w i i V x) := by
  rw [← convTime_phase]
  simp only [convTime,cross,map_smul,_root_.smul_apply,intervalIntegral.integral_smul]

lemma rhs_phase (w h k : ℂ) (a : Fields) (i : Side) (x : ℝ) :
    rhs w (charge h k i) (charge h k i.other) i (restore w (component a i))
      (restore w (component a i.other)) x =
      Arc.phase w x • drive false w h k a i x := by
  rw [rhs,common,convTime_phase,convTime_cross]
  simp only [cross,physicalK,drive,source,kernelAt,Bool.false_eq_true,ite_false]
  module

lemma Fixed.system (s : Fixed w h k a) :
    System w h k (restore w (component a .plus)) (restore w (component a .minus)) := by
  have hc (i) : ContinuousOn (restore w (component a i)) Below :=
    (phase_cont w).continuousOn.smul (component_cont s.cont i)
  refine ⟨hc _,hc _,fun x hx n hn => ?_,fun x hx n hn => ?_,fun x hx n hn => ?_⟩
  · have he (i) : restore w (component a i) x n = 0 := by
      rw [restore,Arc.smul_apply,(component_shape s.shapes i hx).parity n
        (by have := Int.odd_iff.mp hn; omega),mul_zero]
    exact ⟨he _,he _⟩
  · have hv := rhs_phase w h k a .plus x
    simp only [charge,Side.other] at hv
    rw [hv,restore,Arc.smul_apply,Arc.smul_apply,← s.plus (Ioo_subset_Ico_self hx) hn]
    ring
  have hv := rhs_phase w h k a .minus x
  simp only [charge,Side.other] at hv
  rw [hv,restore,Arc.smul_apply,Arc.smul_apply]
  change (w*x-symbol n)*(Arc.phase w x*(a x).2.2 n) = _
  linear_combination Arc.phase w x * s.minus (Ioo_subset_Icc_self hx) hn

lemma Fixed.normalized (s : Fixed w h k a) (hx : x ∈ Below) :
    (rho x:ℂ)*restore w (component a .plus) x 0 = Arc.phase w x*(a x).1 := by
  rw [restore,Arc.smul_apply,component_center s.shapes (Ico_subset_Icc_self hx),
    Complex.real_smul,fWeight_eq hx.2.le,Complex.ofReal_inv]
  have h₁ := Complex.ofReal_ne_zero.mpr (rho_pos hx.2).ne'
  field_simp

def Limit (h k w : ℂ) := (sol h k w 1).1

lemma left_span : 𝓝[<] (1:ℝ) ≤ 𝓝[Span] 1 := by
  apply le_inf nhdsWithin_le_nhds
  exact le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)

lemma Fixed.left (s : Fixed w h k a) :
    Tendsto (fun x : ℝ => (rho x:ℂ)*restore w (component a .plus) x 0)
      (𝓝[<] (1:ℝ)) (𝓝 (a 1).1) := by
  have ht := (s.cont.fst 1 (show (1:ℝ) ∈ Span from ⟨zero_le_one,le_rfl⟩)).tendsto.mono_left left_span
  have hp := ((phase_cont w).tendsto 1).mono_left
    (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  rw [phase_one] at hp
  simpa only [one_mul] using (hp.mul ht).congr'
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (show (0:ℝ)<1 from one_pos))).mono
      fun x hx => (s.normalized (Ioo_subset_Ico_self hx)).symm)

lemma limit_param (h k : ℂ) : DifferentiableOn ℂ (Limit h k) zone :=
  (sol_param h k (show (1:ℝ) ∈ Span from ⟨zero_le_one,le_rfl⟩)).fst

lemma response (hw : w ∈ zone) (hn : ‖w‖ = 1) (h k : ℂ) :
    Response w h k (Limit h k w) := by
  have hs := odd_system hw hn
  have he := sol_fixed hw h k
  exact ⟨_,_,_,_,hs,(system_iff hw (kernels hw hn hs)).mpr he.system,he.left⟩

end EvenFlow
end DelayedHopf
