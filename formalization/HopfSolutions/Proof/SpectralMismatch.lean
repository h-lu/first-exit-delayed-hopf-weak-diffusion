module

public import HopfSolutions.Proof.SpectralLinear

/-! Exact decomposition of the wall defect into two aliasing errors and the omitted Taylor derivatives. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spectral

open Tracks Cells Wiener

variable {a : Data} {η r s t b A B C D R L : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j n : ℤ} {m k d : ℕ} {w z : ℂ} {F : Trace}
variable {χ χ₀ : ℝ} {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}

def mismatch (a : Data) (η χ : ℝ) (X : Space) (m : ℕ) (F : Trace) (z : ℂ) :=
  (η:ℂ) • entry a η X m (Section.flow a η χ F) z -
    fastRhs a η χ X (Initial.sectionTime a η z) (entry a η X m F z)

lemma reflection (a : Data) (η χ : ℝ) (X : Space) (m : ℕ) (F : Trace) (z : ℂ) :
    mismatch a η χ X m F z = rev (mismatch a η χ X m F (conj z)) := by
  have he (F) : entry a η X m F z = rev (entry a η X m F (conj z)) :=
    (congrFun (entry_sym a η X m F) z).symm
  unfold mismatch
  rw [he,he F,fast_rev]
  funext i n d
  simp [Initial.sectionTime,rev]

def omitted (a : Data) (η : ℝ) (X : Space) (m : ℕ) (f : ℤ → ℂ) (d : ℕ) :=
  if m < d then lift a η X f d else 0

def last (a : Data) (η : ℝ) (X : Space) (m : ℕ) (f : ℤ → ℂ) (d : ℕ) (n : ℤ) :=
  cross a η n d * omitted a η X m f (d+1) n +
    second a η d * omitted a η X m f (d+2) n

lemma sum_omitted (a : Data) (η : ℝ) (X : Space) (m : ℕ) (F : Trace) (z : ℂ) (d n) :
    lift a η X (F z) d n =
      entry a η X m F z .direct n d + omitted a η X m (F z) d n := by
  by_cases h : d ≤ m <;>
    simp [entry,truncate,initialJet,bandTaylor,lift,omitted,h,Nat.not_lt.mpr,not_le.mp]

def nlError (a : Data) (η : ℝ) (X : Space) (F : Trace) (z : ℂ) (d : ℕ) :=
  lift a η X (react F z) d -
    triple (lift a η X (F z)) (lift a η X (F z)) (lift a η X (mirror (F (conj z)))) d

lemma separate (ha : a.Valid) (he : 0 < η) (hd : d ≤ m) (χ : ℝ) (X : Space) (F : Trace) (z : ℂ) :
    line (mismatch a η χ X m F z) .direct d =
      last a η X m (F z) d + ((-beta χ) • nlError a η X F z d +
        ((η:ℂ)^2) • (lift a η X (src a) d - central a X d)) := by
  funext n
  have hw := lift_flow ha he χ F z X d n
  rw [sum_omitted _ _ _ m F z (d+1),sum_omitted _ _ _ m F z (d+2),
    ← entry_direct (F := F) (z := z) hd,
    ← entry_direct (F := Section.flow a η χ F) (z := z) hd] at hw
  simp only [nlError,← entry_cube (m := m) hd,last,central,mismatch,line,Pi.sub_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,fastRhs,Channel.coeff,id_eq]
  unfold line cross second diff at hw
  unfold cross second diff
  split_ifs <;> linear_combination hw

end Spectral
end DelayedHopf
