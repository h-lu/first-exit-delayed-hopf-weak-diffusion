module

public import HopfSolutions.Proof.ModLinear

/-! Separate carries of the cubic and the source from truncation of the linear displacement operators. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Modulated

open Tracks Cells Wiener Spectral
variable {a : Data} {η r s b A B C D R L χ χ₀ K : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j l n : ℤ} {m k d : ℕ} {w z t e : ℂ} {F : Trace}
variable {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}
lemma sum_omitted (a : Data) (η : ℝ) (X : Space) (m : ℕ) (z : ℂ) (F : Trace) (t : ℂ) (d n) :
    lift a η X (twist a η z (F t)) d n =
      seed a η X z m F t .direct n d + Spectral.omitted a η X m (twist a η z (F t)) d n := by
  by_cases h : d ≤ m <;>
    simp [seed,truncate,raw,lift,Spectral.omitted,h,Nat.not_lt.mpr,not_le.mp]

def nonlinear (a : Data) (η : ℝ) (X : Space) (z : ℂ) (F : Trace) (t : ℂ) (d : ℕ) :=
  lift a η X (twist a η z (react F t)) d -
    Spectral.triple (lift a η X (twist a η z (F t))) (lift a η X (twist a η z (F t))) (lift a η X (twist a η z (mirror (F (conj t))))) d

lemma separate (ha : a.Valid) (hn : 0 < N a η) (he : 0 < η) (hd : d ≤ m) (χ : ℝ) (X : Space) (z : ℂ) (F : Trace) (t : ℂ) :
    line (difference a η χ X z m F t) .direct d =
      last a η X m (twist a η z (F t)) d + ((-beta χ) • nonlinear a η X z F t d +
        ((η:ℂ)^2) • (lift a η X (twist a η z (src a)) d - center a X z d)) := by
  funext n
  have hw := Modulated.lift_flow ha he χ F z t X d n
  rw [Modulated.sum_omitted _ _ _ m z F t (d+1),Modulated.sum_omitted _ _ _ m z F t (d+2),
    ← seed_direct (F := F) (z := z) (t := t) hd,
    ← seed_direct (F := Section.flow a η χ F) (z := z) (t := t) hd] at hw
  simp only [nonlinear,← seed_cube (m := m) hn hd,last,center,difference,line,Pi.sub_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,rhs,Channel.coeff,id_eq]
  unfold line cross second diff at hw
  unfold cross second diff
  split_ifs <;> linear_combination hw

end Modulated
end DelayedHopf
