module

public import HopfSolutions.Proof.EvenIntCompare
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! A one-sided fractional endpoint law for a continuous primitive. -/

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

variable {f g : ℝ → ℂ}

def increment (f : ℝ → ℂ) (r : ℝ) := (f 1 - f (1-r)) / (↑(r^(2/3:ℝ)):ℂ)
def stretch (t : ℝ) := 1-t^(3/2:ℝ)
def gap (f : ℝ → ℂ) (t : ℝ) := f 1 - f (stretch t)

lemma stretch_in (ht : t ∈ Interior) : stretch t ∈ Interior :=
  ⟨sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 (by norm_num)),
    sub_lt_self _ (Real.rpow_pos_of_pos ht.1 _)⟩

lemma stretch_zero : stretch 0 = 1 := by simp [stretch,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]

lemma stretch_cont : Continuous stretch :=
  continuous_const.sub (Real.continuous_rpow_const (by norm_num))

lemma stretch_lim : Tendsto stretch (𝓝[>] 0) (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Drift.small.mono fun t ht => (stretch_in ht).2⟩
  simpa only [stretch_zero] using (stretch_cont.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))

lemma gap_deriv (hd : ∀ t ∈ Interior, HasDerivAt f (g t) t) (ht : t ∈ Interior) :
    HasDerivAt (gap f) (3/2*((↑((1-stretch t)^(1/3:ℝ)):ℂ)*g (stretch t))) t := by
  have hs : HasDerivAt stretch (-(3/2*t^(3/2-1:ℝ))) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).const_sub 1
  have hp : (1-stretch t)^(1/3:ℝ) = t^(3/2-1:ℝ) := by
    rw [stretch,sub_sub_cancel,← Real.rpow_mul ht.1.le]
    norm_num
  convert ((hd _ (stretch_in ht)).scomp t hs).const_sub (f 1) using 1
  · rfl
  rw [hp,Complex.real_smul]
  push_cast
  ring

lemma endpoint (hc : ContinuousAt f 1) (hd : ∀ t ∈ Interior, HasDerivAt f (g t) t)
    (hl : Tendsto (fun t : ℝ => (↑((1-t)^(1/3:ℝ)):ℂ)*g t) (𝓝[<] 1) (𝓝 z)) :
    Tendsto (increment f) (𝓝[>] 0) (𝓝 (3/2*z)) := by
  have h₀ : ContinuousAt (gap f) 0 := by
    have ht : ContinuousAt f (stretch 0) := by rw [stretch_zero]; exact hc
    exact continuousAt_const.sub (ht.comp stretch_cont.continuousAt)
  have h₁ : HasDerivWithinAt (gap f) (3/2*z) (Ici 0) 0 := by
    apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Interior) _
      h₀.continuousWithinAt Drift.small
    · exact ((hl.comp stretch_lim).const_mul (3/2)).congr'
        (Drift.small.mono fun t ht => (gap_deriv hd ht).deriv.symm)
    exact fun t ht => (gap_deriv hd ht).differentiableAt.differentiableWithinAt
  have h₂ := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
    (h₁.mono Ioi_subset_Ici_self)
  have h₃ : Tendsto (fun r : ℝ => r^(2/3:ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Drift.small.mono fun _ hr => Real.rpow_pos_of_pos hr.1 _⟩
    simpa only [Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)] using
      (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 2/3)).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
  apply (h₂.comp h₃).congr'
  filter_upwards [Drift.small] with r hr
  change (r^(2/3:ℝ)-0)⁻¹ • (gap f (r^(2/3:ℝ))-gap f 0) = increment f r
  have he : stretch (r^(2/3:ℝ)) = 1-r := by
    rw [stretch,← Real.rpow_mul hr.1.le]
    norm_num
  rw [gap,gap,stretch_zero,sub_self,sub_zero,sub_zero,he,Complex.real_smul,
    Complex.ofReal_inv,← div_eq_inv_mul,increment]

end EvenIntegral
end DelayedHopf
