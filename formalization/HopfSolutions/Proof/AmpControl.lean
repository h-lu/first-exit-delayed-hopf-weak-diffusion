module

public import HopfSolutions.Proof.AmpSimplify
public import HopfSolutions.Proof.SegmentContinue

/-! Scalar comparison with a variable rate and a provisional bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Amplify

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}

variable {f₁ f₂ g₁ g₂ α β w₀ : ℝ → ℝ}

lemma mono_support (h : Support f₁ I t A) {I' : Set ℝ} (hi : I' ⊆ I) :
    Support f₁ I' t A := by
  obtain ⟨g,d,hd,hg,hf,hb⟩ := h
  exact ⟨g,d,hd.mono hi,hg,fun s hs => hf s (hi hs),hb⟩

theorem comparison (hxy : x ≤ y) (hc : ContinuousOn f₁ (Icc x y))
    (h₀ : f₁ x ≤ g₁ x)
    (ha : ∀ t ∈ Icc x y, α t ≤ K)
    (hf : ∀ t ∈ Icc x y, Support f₁ (Icc x y) t (α t*f₁ t + β t))
    (hg : ∀ t ∈ Icc x y, HasDerivAt g₁ (g₂ t) t)
    (hd : ∀ t ∈ Icc x y, α t*g₁ t + β t ≤ g₂ t) :
    f₁ y ≤ g₁ y := by
  apply compare_le hc (fun t ht => (hg t ht).continuousAt.continuousWithinAt) h₀ hxy K
  intro t ht he
  have hh := Ioc_subset_Icc_self ht
  refine ⟨_,_,hf _ hh,(hg _ hh).hasDerivWithinAt,?_⟩
  linarith only [hd t hh,mul_le_mul_of_nonneg_right (ha t hh) (sub_nonneg.mpr he.le)]

theorem bootstrap (hxy : x ≤ y) (hc : ContinuousOn f₁ (Icc x y))
    (hw : ContinuousOn w₀ (Icc x y)) (h₀ : f₁ x ≤ g₁ x)
    (ha : ∀ t ∈ Icc x y, α t ≤ K)
    (hf : ∀ t ∈ Icc x y, f₁ t ≤ w₀ t → Support f₁ (Icc x y) t (α t*f₁ t + β t))
    (hg : ∀ t ∈ Icc x y, HasDerivAt g₁ (g₂ t) t)
    (hd : ∀ t ∈ Icc x y, α t*g₁ t + β t ≤ g₂ t)
    (hl : ∀ t ∈ Icc x y, g₁ t < w₀ t) :
    ∀ t ∈ Icc x y, f₁ t ≤ g₁ t := by
  have h (t) (ht : t ∈ Icc x y) (hb : ∀ s ∈ Icc x t, f₁ s ≤ w₀ s) : f₁ t ≤ g₁ t := by
    have hi : Icc x t ⊆ Icc x y := Icc_subset_Icc_right ht.2
    exact comparison ht.1 (hc.mono hi) h₀ (fun s hs => ha _ (hi hs))
      (fun s hs => mono_support (hf _ (hi hs) (hb _ hs)) hi)
      (fun s hs => hg _ (hi hs)) (fun s hs => hd _ (hi hs))
  have hh (t) (ht : t ∈ Icc x y) : f₁ t < w₀ t := by
    apply sub_neg.mp
    apply Segment.contact ht.1 ((hc.sub hw).mono (Icc_subset_Icc_right ht.2))
      (sub_neg.mpr (h₀.trans_lt (hl _ (left_mem_Icc.mpr hxy))))
    intro s hs hs'
    have hm : s ∈ Icc x y := ⟨hs.1,hs.2.trans ht.2⟩
    exact sub_neg.mpr ((h _ hm (fun a ha => sub_nonpos.mp (hs' _ ha))).trans_lt (hl _ hm))
  exact fun t ht => h _ ht (fun s hs => (hh s ⟨hs.1,hs.2.trans ht.2⟩).le)

end Amplify
end DelayedHopf
