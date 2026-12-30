module

public import HopfSolutions.Proof.BandContinue

/-! Treating the physical clock as one additional state variable. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Orbit (F : ℝ × E → E) (x : E) (T : ℝ) (q : ℝ → E) :=
  q 0 = x ∧ ∀ t ∈ Icc 0 T, HasDerivAt q (F (t,q t)) t

lemma lift_orbit {F : ℝ × E → E} {y : E} {q : ℝ → ℝ × E}
    (h : Flow.Segment (fun z => ((1:ℝ),F z)) (0,y) T q) :
    (∀ t ∈ Icc 0 T, (q t).1 = t) ∧ Orbit F y T (fun t => (q t).2) := by
  have he (t) (ht : t ∈ Icc 0 T) : HasDerivAt (fun t => (q t).1) 1 t :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt _ (h.2 t ht)
  have hh : ∀ t ∈ Icc 0 T, (q t).1 = t :=
    eq_of_has_deriv_right_eq (f := fun t => (q t).1) (g := fun t => t) (f' := fun _ => 1)
      (fun s hs => (he s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (fun s _ => (hasDerivAt_id' s).hasDerivWithinAt)
      (fun s hs => (he s hs).continuousAt.continuousWithinAt)
      continuousOn_id (congrArg Prod.fst h.1)
  refine ⟨hh,congrArg Prod.snd h.1,fun t ht => ?_⟩
  rw [show (t,(q t).2) = q t from Prod.ext (hh _ ht).symm rfl]
  exact (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt _ (h.2 t ht)

variable [ProperSpace E]

theorem IVP {F : ℝ × E → E} {y : E} (hf : ContDiff ℝ 1 F)
    (ht : 0 ≤ T) (hy : ‖y‖ ≤ B)
    (hb : ∀ t ∈ Icc 0 T, ∀ q, Orbit F y t q → ‖q t‖ ≤ B) :
    ∃ q, Orbit F y T q := by
  have h : ContDiff ℝ 1 (fun z => ((1:ℝ),F z)) := contDiff_const.prodMk hf
  have h₀ : ‖((0:ℝ),y)‖ ≤ max T B := by
    simp only [Prod.norm_def,norm_zero]
    exact max_le_max ht hy
  suffices ∃ q, Flow.Segment (fun z => ((1:ℝ),F z)) (0,y) T q by
    obtain ⟨q,hq⟩ := this
    exact ⟨_,(lift_orbit hq).2⟩
  apply continue_until h ht h₀
  intro t h₁ q hq
  obtain ⟨h₂,h₃⟩ := lift_orbit hq
  rw [Prod.norm_def,h₂ _ (right_mem_Icc.mpr h₁.1),Real.norm_of_nonneg h₁.1]
  exact max_le_max h₁.2 (hb _ h₁ _ h₃)

end Band
end DelayedHopf
