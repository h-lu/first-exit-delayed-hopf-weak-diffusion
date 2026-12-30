module

public import HopfSolutions.Proof.ShiftSplit

/-! Comparison of a finite collection of modes along a signed time parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Shift

open Tracks Spectral Passage Growth Dependence Recenter
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

variable {Y Z : ℝ → Jet} {T : ℝ} {π₀ : Channel → ℤ → ℂ}

open Fast
variable {G₁ : Fast.System} {k₁ : ℕ}
variable {ρ ν σ : ℝ} {E : ℝ → Jet} {u : ℝ → ℝ} {J₀ : Finset ℤ}

namespace Coupled
variable (h : Coupled G₁ m r T C M A ρ B Y Z E)
include h

lemma direction (hs : s ∈ I) (hu : MapsTo u I (Icc 0 T)) (hu' : HasDerivWithinAt u σ I s)
    (hσ : |σ| = 1) (hc : σ * -(G₁.heat i n).re + C*freq n ≤ ν) :
    Support (fun x => pnorm m r (Z (u x) i n)) I s
      (ν*pnorm m r (Z (u s) i n) + pnorm m r (drive G₁ (u s) (Y (u s)) (Z (u s)) (E (u s)) i n)) := by
  let V := G₁.lin (u s) (Z (u s)) i n +
    drive G₁ (u s) (Y (u s)) (Z (u s)) (E (u s)) i n
  have he (d) (hd : d ≤ m) : HasDerivWithinAt (fun x => Z (u x) i n d)
      ((σ:ℂ)* -G₁.heat i n * Z (u s) i n d + ((σ:ℂ) • V) d) I s := by
    have ht := (h.equation _ (hu hs) i n d hd).scomp s hu' hu
    convert ht using 1
    · rfl
    simp only [variation,Complex.real_smul,V,drive,Fast.System.react,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
    ring
  apply (fixed_support (u := fun x => Z (u x) i n) h.hr hs he).le
  rw [pnorm_scale,Complex.norm_real,Real.norm_eq_abs,hσ,one_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.neg_re]
  exact (add_le_add le_rfl (h.mode_cost (hu hs) i n)).trans (by
    rw [← add_assoc,← add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hc (pnorm_nn h.hr.le _ _)) le_rfl)

lemma compare (hL : 0 ≤ L) (hz : Envelope m r T ρ L Z)
    (hu : MapsTo u (Icc 0 t) (Icc 0 T)) (hu' : ∀ s ∈ Icc 0 t, HasDerivWithinAt u σ (Icc 0 t) s)
    (ht : 0 ≤ t) (hσ : |σ| = 1)
    (hc : ∀ n ∈ J₀, σ * -(G₁.heat i n).re + C*freq n ≤ 2*ρ*σ-ρ)
    (hi : ∑ n ∈ J₀, pnorm m r (Z (u 0) i n) ≤ B*weight ρ (u 0)) :
    ∑ n ∈ J₀, pnorm m r (Z (u t) i n) ≤ (B+L/8)*weight ρ (u t) := by
  let f := fun s => ∑ n ∈ J₀, pnorm m r (Z (u s) i n)
  let g := fun s => (B+L/8)*weight ρ (u s)
  have ha (s) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt g (2*ρ*σ*g s) (Icc 0 t) s := by
    convert (((hu' s hs).const_mul (2*ρ)).exp.const_mul (B+L/8)) using 1
    · rfl
    unfold g weight
    ring
  have hf : ContinuousOn f (Icc 0 t) := by
    refine continuousOn_finsetSum _ fun n _ => pnorm_cont _ continuousOn_const fun d _ => ?_
    exact (h.cont i n d).comp (fun s hs => (hu' s hs).continuousWithinAt) hu
  have hi' : f 0 ≤ g 0 := hi.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (weight_pos ..).le)
  apply compare_le hf (fun s hs => (ha s hs).continuousWithinAt) hi' ht (2*ρ*σ-ρ)
  intro s hs _
  have hh := Ioc_subset_Icc_self hs
  have he := h.drive_sum hL hz (hu hh) i J₀
  have hd := Support.sum (fun n hn => h.direction hh hu (hu' s hh) hσ (hc n hn))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hd
  refine ⟨_,_,hd,ha s hh,?_⟩
  unfold f g
  linarith only [he]

end Coupled

end Shift
end DelayedHopf
