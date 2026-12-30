module

public import HopfSolutions.Proof.LogisticTail

/-! Physical times and the sensitivity estimate in the range supplied by persistence. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Logistic

variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p P ρ s t y z x r l M D w : ℝ}
variable {X : Space} {u : Trajectory} {e : Extraction} {d : ℕ} {V : Variations}

variable {h₁ h₂ C₅ δ : ℝ} {C : Covers}

lemma late_range (ha : a.Valid) (he : 0 < η) (hg : 0 ≤ gap a η X)
    (hb : h₁ < b.g₀/4) (hh : 2*h₁ < h₂)
    (ho : offset a b η ≤ min (b.g₀/4) h₁)
    (ht : 0 ≤ t) (hl : 0 ≤ l)
    (hs : height a b η χ X (t+l) ≤ h₁) :
    gap a η X ≤ b.g₀/2 ∧ l ≤ h₂/η := by
  rw [height_eq ha he] at hs
  obtain ⟨h₁',h₂'⟩ := le_min_iff.mp ho
  have h₃ := mul_nonneg he.le ht
  have h₄ := mul_nonneg he.le hl
  rw [le_div_iff₀ he]
  constructor <;> linarith

def Accurate (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (X : Space)
    (s δ : ℝ) :=
  let w := profile a b η χ u .mixed (height a b η χ X s) X
  let t := fromVertex a b η χ X s
  t ∈ a.window ∧ |‖u t X‖^2 - w| ≤ δ*(weight (plateau a η) w + η)

theorem persist (ha : a.Valid) (hl : Lattice a b.g₀) (h₁p : 0 < h₁)
    (h₁b : h₁ < b.g₀/4) (hv : 0 < v) (hP : Persistence a b χ₀ h₁ v C) :
    ∃ M > (0:ℝ), ∀ δ > (0:ℝ), Uniform a χ₀ fun η χ u =>
      ∀ X ∈ sublevel a η b.g₀, X ∉ omitted η (C η χ u) →
      let t := thresholdTime a b η χ u X v
      ∀ B, Timing a.p η (seed a b η χ u X) v t B →
      ∀ s, M*L η ≤ s-t → height a b η χ X s ≤ h₁ → Accurate a b η χ u X s δ := by
  obtain ⟨h₂,C₅,K,hh,hC,hK,h⟩ := hP
  obtain ⟨_,_,hm⟩ := hl.2.1
  refine ⟨max C₅ (1/a.p),lt_max_of_lt_left hC,fun δ hd => ?_⟩
  filter_upwards [eta_small,h,hm,negligible v hK hd,
    (offset_zero a b).eventually_le_const (lt_min (show 0 < b.g₀/4 from
      h₁p.trans h₁b) h₁p),
    (plateau_tendsto a).eventually_le_const (show a.p < 2 by linarith [ha.p_lt_one])]
    with η he hη hw hr ho hp χ hc u hu X hx hxo t B ht s hs hsh
  have hL : 0 ≤ L η := zero_le_one.trans he.2.2.1
  have ht₁ := (mul_le_mul_of_nonneg_right (le_max_left ..) hL).trans hs
  have ht₂ := (mul_le_mul_of_nonneg_right (le_max_right ..) hL).trans hs
  have hx' := ((Clock.sublevel_iff ..).mp hx).1
  obtain ⟨hg,hd'⟩ := late_range ha he.1 (Clock.gap_nonneg hw.2.1 hx') h₁b hh ho ht.pos.le
    ((mul_nonneg hC.le hL).trans ht₁) (by rw [add_sub_cancel]; exact hsh)
  have hw' := hη _ hc _ hu X ((Clock.sublevel_iff ..).mpr ⟨hx',hg⟩) hxo (s-t) ⟨ht₁,hd'⟩
  dsimp only at hw'
  change _ ∈ a.window ∧ _ at hw'
  have hts : thresholdTime a b η χ u X v + (s-t) = s := add_sub_cancel .. 
  rw [hts] at hw'
  refine ⟨hw'.1,?_⟩
  apply (abs_sub_le _ (plateau a η) _).trans
  rw [beyond ha he.1 hx ht]
  apply (add_le_add hw'.2 (gap_late ha he.1 hp hv ht₂)).trans
  have hw₁ := ha.plateau_pos he.1
  exact hr.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (weight_nn hw₁ ⟨curve_nn hw₁ _,(curve_upper hw₁ _).le⟩)) hd.le)

end Logistic
end DelayedHopf
