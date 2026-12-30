module

public import HopfSolutions.Proof.EvenIntSegment

/-! Integration commutes with the Volterra convolution on every subinterval below one. -/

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

lemma delay_mem (hx : x ∈ Below) (ht : t ∈ Icc 0 x) (hv : v ∈ Icc 0 t) :
    t-v ∈ Below := initial_seg hx ⟨sub_nonneg.mpr hv.2,(sub_le_self _ hv.1).trans ht.2⟩

lemma prim_history (hd : ContinuousOn D Span) (hu : ContinuousOn U Below)
    (hx : x ∈ Below) : prim (convTime D U) x = convTime D (prim U) x := by
  let G := fun t v : ℝ => Arc.mul (D v) (U (t-v))
  let F := fun t v : ℝ => Arc.mul (D v) (prim U (t-v))
  have hvx {t v : ℝ} (ht : t ∈ Icc 0 x) (hv : v ∈ Icc 0 t) :
      v ∈ Span := ⟨hv.1,hv.2.trans (ht.2.trans hx.2.le)⟩
  have hc : ContinuousOn (Function.uncurry G) (region x) := by
    have h₁ : ContinuousOn (fun p : ℝ × ℝ => D p.2) (region x) :=
      hd.comp continuous_snd.continuousOn (fun _ h =>
        hvx ⟨(h.1.trans h.2.1).le,h.2.2.le⟩ ⟨h.1.le,h.2.1.le⟩)
    have h₂ : ContinuousOn (fun p : ℝ × ℝ => U (p.1-p.2)) (region x) :=
      hu.comp (continuous_fst.sub continuous_snd).continuousOn
        (fun _ h => delay_mem hx ⟨(h.1.trans h.2.1).le,h.2.2.le⟩ ⟨h.1.le,h.2.1.le⟩)
    exact Arc.continuous_mul.comp_continuousOn (h₁.prodMk h₂)
  have hi (t : ℝ) (ht : t ∈ Ioo 0 x) : IntervalIntegrable (G t) volume 0 t := by
    have h₁ := hd.mono (show Icc 0 t ⊆ Span from fun _ hv => hvx (Ioo_subset_Icc_self ht) hv)
    have h₂ : ContinuousOn (fun v => U (t-v)) (Icc 0 t) :=
      hu.comp (continuous_const.sub continuous_id).continuousOn
        (fun _ hv => delay_mem hx (Ioo_subset_Icc_self ht) hv)
    exact (Arc.continuous_mul.comp_continuousOn (h₁.prodMk h₂)).intervalIntegrable_of_Icc ht.1.le
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  obtain ⟨N,hn⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu.mono (initial_seg hx))
  have hb (t : ℝ) (ht : t ∈ Ioo 0 x) :
      (∫ v in (0:ℝ)..t, ‖G t v‖) ≤ x*(|M| * |N|) := by
    apply le_trans (intervalIntegral.integral_mono_on ht.1.le (hi t ht).norm
      (intervalIntegrable_const (c := |M| * |N|)) ?_)
    · rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      gcongr
      exact ht.2.le
    intro v hv
    exact (Arc.mul_norm ..).trans (mul_le_mul
      ((hm v (hvx (Ioo_subset_Icc_self ht) hv)).trans (le_abs_self _))
      ((hn _ ⟨sub_nonneg.mpr hv.2,(sub_le_self _ hv.1).trans ht.2.le⟩).trans
        (le_abs_self _)) (norm_nonneg _) (abs_nonneg _))
  have hf (v : ℝ) (hv : v ∈ Ioo 0 x) : ContinuousOn (fun t => F t v) (Icc v x) :=
    (Arc.mul (D v)).continuous.comp_continuousOn ((prim_below hu).comp
      (continuous_id.sub continuous_const).continuousOn
      (fun _ ht => delay_mem hx ⟨hv.1.le.trans ht.1,ht.2⟩ ⟨hv.1.le,ht.1⟩))
  have hder (v : ℝ) (hv : v ∈ Ioo 0 x) (t : ℝ) (ht : t ∈ Ioo v x) :
      HasDerivAt (fun t => F t v) (G t v) t := by
    have hh : t-v ∈ Interior :=
      ⟨sub_pos.mpr ht.1,(sub_le_self _ hv.1.le).trans_lt (ht.2.trans hx.2)⟩
    exact ((Arc.mul (D v)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      ((below_deriv hu hh).comp_sub_const t v)
  have he := triangle_ftc hx.1 hc hi hb hf hder
  simp only [F,G,sub_self,prim_zero,map_zero,sub_zero] at he
  rw [prim]
  rw [reverse_vol D (Bromwich.prim U)]
  simpa only [reverse_vol] using! he

end EvenIntegral
end DelayedHopf
