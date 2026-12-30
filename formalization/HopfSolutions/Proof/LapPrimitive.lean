module

public import HopfSolutions.Proof.LapTranslation
public import HopfSolutions.Proof.EvenUnique

/-! The primitive and Volterra convolution on the positive half-line. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Bromwich

open Emission

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup G] [NormedSpace ℂ G]
variable [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {a : Data} {b : Setup} {Y : Inner} {k x y t r s u v α γ δ ε B C K D M L : ℝ}
variable {z w c : ℂ} {n : ℤ} {F : ℂ → E} {f : ℝ → E} {A : ℂ → Modes} {P Q : Spectrum}

open EvenFlow

def prim (f : ℝ → E) (x : ℝ) := ∫ t in (0:ℝ)..x, f t

lemma prim_zero (f : ℝ → E) : prim f 0 = 0 := intervalIntegral.integral_same

lemma prim_neg (hs : ∀ ⦃x⦄, x < 0 → f x = 0) (hx : x < 0) : prim f x = 0 := by
  unfold prim
  have h : EqOn f (fun _ => 0) (uIoo 0 x) := by
    rw [uIoo_of_ge hx.le]
    exact fun _ ht => hs ht.2
  simp [intervalIntegral.integral_congr_uIoo h]

lemma causal_cont {G : ℝ → ℝ → E} (hc : Continuous (Function.uncurry G)) :
    Continuous (fun x => ∫ v in (0:ℝ)..x, G x v) :=
  (intervalIntegral.continuous_parametric_primitive_of_continuous hc).comp
    (continuous_id.prodMk continuous_id)

lemma prim_cont (hc : ContinuousOn f (Ici 0)) :
    ContinuousOn (prim f) (Ici 0) := by
  have h : Continuous (fun x : ℝ => f (max x 0)) :=
    hc.comp_continuous (continuous_id.max continuous_const) (fun _ => le_max_right ..)
  refine (causal_cont (G := fun _ v => f (max v 0)) (h.comp continuous_snd)).continuousOn.congr ?_
  intro x hx
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (show 0 ≤ x from hx)]
  intro v hv
  simp only [max_eq_left hv.1]

lemma convTime_neg (hp : ∀ ⦃x⦄, x < 0 → P x = 0) (hx : x < 0) :
    convTime P Q x = 0 := by
  unfold convTime
  have h : EqOn (fun v => Arc.mul (P (x-v)) (Q v)) (fun _ => 0) (uIoo 0 x) := by
    rw [uIoo_of_ge hx.le]
    intro v hv
    simp [hp (sub_neg.mpr hv.1)]
  simp [intervalIntegral.integral_congr_uIoo h]

lemma convTime_cont (hp : ContinuousOn P (Ici 0)) (hq : ContinuousOn Q (Ici 0)) :
    ContinuousOn (convTime P Q) (Ici 0) := by
  have h₁ : Continuous (fun p : ℝ × ℝ => P (max (p.1-p.2) 0)) :=
    hp.comp_continuous ((continuous_fst.sub continuous_snd).max continuous_const)
      (fun _ => le_max_right ..)
  have h₂ : Continuous (fun p : ℝ × ℝ => Q (max p.2 0)) :=
    hq.comp_continuous (continuous_snd.max continuous_const) (fun _ => le_max_right ..)
  refine (causal_cont (G := fun x v => Arc.mul (P (max (x-v) 0)) (Q (max v 0)))
    (Arc.continuous_mul.comp (h₁.prodMk h₂))).continuousOn.congr ?_
  intro x hx
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (show 0 ≤ x from hx)]
  intro v hv
  simp only [max_eq_left hv.1,max_eq_left (sub_nonneg.mpr hv.2)]

lemma Pair.prim [CompleteSpace E] (hf : Pair k f F) (hk : 0 ≤ k)
    (hc : ContinuousOn f (Ici 0)) : Pair k (prim f) (fun z => z⁻¹ • F z) := by
  let T : ℂ →L[ℂ] E →L[ℂ] E := ContinuousLinearMap.lsmul ℂ ℂ
  apply (unit_pair hk).product hf T (fun _ hx => prim_neg hf.support hx)
    ((prim_cont hc).mono Ioi_subset_Ici_self)
  intro x hx
  rw [(unit_pair hk).conv_swap hf T hx.le]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le hx.le]
  intro v hv
  change kernel 1 (x-v) • f v = f v
  simp [kernel_pos _ (sub_pos.mpr hv.2)]

lemma Pair.vol {A' : ℂ → Modes} (hp : Pair k P A) (hq : Pair k Q A')
    (hP : ContinuousOn P (Ici 0)) (hQ : ContinuousOn Q (Ici 0)) :
    Pair k (convTime P Q) (fun z => Arc.mul (A z) (A' z)) :=
  hp.product hq Arc.mul (fun _ hx => convTime_neg hp.support hx)
    ((convTime_cont hP hQ).mono Ioi_subset_Ici_self) (fun _ hx => hp.conv_swap hq Arc.mul hx.le)

end Bromwich
end DelayedHopf
