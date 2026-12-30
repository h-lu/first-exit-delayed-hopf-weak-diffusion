module

public import HopfSolutions.Proof.EvenIntKernels

/-! Subtraction of primitive systems with the same data and a bound for the homogeneous source. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenIntegral

open Emission Bromwich EvenFlow

variable {a : Data} {b : Setup} {Y : Inner} {K x t v r B C L : ℝ} {z c w h k : ℂ} {n : ℤ}
variable {P Q R S D E U V : Spectrum} {A G H J : ℂ → Modes}

lemma conv_sub (hd : ContinuousOn D Span) (hu : ContinuousOn U Below)
    (hr : ContinuousOn R Below) (hx : x ∈ Below) :
    convTime D (U-R) x = convTime D U x - convTime D R x := by
  simp only [convTime,Pi.sub_apply,map_sub]
  exact intervalIntegral.integral_sub (convTime_int hd hu hx) (convTime_int hd hr hx)

lemma source_sub (hd : ContinuousOn D Span) (he : ContinuousOn E Span)
    (hu : ContinuousOn U Below) (hv : ContinuousOn V Below)
    (hr : ContinuousOn R Below) (hs : ContinuousOn S Below) (hx : x ∈ Below) (h k : ℂ) :
    source 0 0 D E (U-R) (V-S) x = source h k D E U V x - source h k D E R S x := by
  have hp : prim (U-R) x = prim U x - prim R x :=
    intervalIntegral.integral_sub (below_int hu hx) (below_int hr hx)
  rw [source,source,source,hp,conv_sub hd hu hr hx,conv_sub he hv hs hx,zero_smul,zero_smul]
  abel

lemma eq_sub (hd : ContinuousOn D Span) (he : ContinuousOn E Span)
    (hu : ContinuousOn U Below) (hv : ContinuousOn V Below)
    (hr : ContinuousOn R Below) (hs : ContinuousOn S Below)
    (h₁ : Equation w h k D E U V) (h₂ : Equation w h k D E R S) :
    Equation w 0 0 D E (U-R) (V-S) := by
  intro x hx n hn
  rw [Pi.sub_apply,Arc.sub_apply,mul_sub,h₁ x hx n hn,h₂ x hx n hn,
    source_sub hd he hu hv hr hs (Ioo_subset_Ico_self hx) h k,Arc.sub_apply,mul_sub]

lemma System.sub (s : System w h k D P Q U V) (t : System w h k D P Q R S)
    (hd : ContinuousOn D Span) (hp : ContinuousOn P Span) (hq : ContinuousOn Q Span) :
    System w 0 0 D P Q (U-R) (V-S) := by
  refine ⟨s.u.sub t.u,s.v.sub t.v,?_,eq_sub hd hp s.u s.v t.u t.v s.plus t.plus,
    eq_sub hd hq s.v s.u t.v t.u s.minus t.minus⟩
  intro x hx n hn
  obtain ⟨a,b⟩ := s.parity x hx n hn
  obtain ⟨c,d⟩ := t.parity x hx n hn
  simp [a,b,c,d]

lemma conv_bound (hd : ∀ y ∈ Span, ‖D y‖ ≤ B) (hu : ContinuousOn U Below)
    (hx : x ∈ Below) : ‖convTime D U x‖ ≤ B * ∫ t in (0:ℝ)..x, ‖U t‖ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hx.1 (Eventually.of_forall
    fun v hv => ?_) ((below_int hu.norm hx).const_mul _)
  exact (Arc.mul_norm ..).trans (mul_le_mul_of_nonneg_right
    (hd _ (sub_mem (Ico_subset_Icc_self hx) ⟨hv.1.le,hv.2⟩)) (norm_nonneg _))

lemma source_bound (hd : ∀ y ∈ Span, ‖D y‖ ≤ B) (he : ∀ y ∈ Span, ‖E y‖ ≤ B)
    (hu : ContinuousOn U Below) (hv : ContinuousOn V Below) (hx : x ∈ Below) :
    ‖source 0 0 D E U V x‖ ≤ (1+B)*cumulative U V x := by
  rw [source,zero_smul,zero_smul,add_zero,add_zero,cumulative]
  have ht : (∫ t in (0:ℝ)..x, total U V t) =
      (∫ t in (0:ℝ)..x, ‖U t‖) + ∫ t in (0:ℝ)..x, ‖V t‖ :=
    intervalIntegral.integral_add (below_int hu.norm hx) (below_int hv.norm hx)
  rw [ht]
  refine (norm_add_le_of_le (norm_add_le_of_le
    (intervalIntegral.norm_integral_le_integral_norm hx.1) (conv_bound hd hu hx))
      (conv_bound he hv hx)).trans ?_
  linarith only [intervalIntegral.integral_nonneg (μ := volume) hx.1
    (fun t _ => norm_nonneg (V t))]

end EvenIntegral
end DelayedHopf
