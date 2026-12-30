module

public import HopfSolutions.Proof.BandHigh
public import HopfSolutions.Proof.LogisticReference

/-! The scalar reference as the unforced spatial jet with an explicit radial error. -/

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

open Fast
variable {ζ : ℂ} {Y : ℝ → ℂ}

def scalar (s χ : ℝ) (z : ℂ) := ((s:ℂ)-Complex.I-beta χ*(‖z‖:ℂ)^2)*z

def plain (F : Fast.System) (t : ℝ) (P : Jet) : Jet :=
  fun i n d => -F.heat i n*P i n d + (F.lin t P + F.react (cubic P)) i n d

lemma force_eq (a b η χ X t P) :
    force a b η χ X t P = plain (actual a b η χ X) t P + (actual a b η χ X).feed := by
  funext i n d
  change fastRhs a η χ X (↑(slow a η (tip a b η χ X)+eps η*t)) P i n d = _
  rw [← actual_rhs]
  simp only [plain,Fast.System.load,Pi.add_apply,add_assoc]

lemma plain_single (a b η χ X t ζ) :
    plain (actual a b η χ X) t (single ζ) =
      single (scalar (fromVertex a b η χ X t) χ ζ) := by
  apply add_right_cancel (b := (actual a b η χ X).feed)
  rw [← force_eq]
  funext i n d
  simp only [force,fastRhs,cubic_single,single_above ζ i n (d+1) (by omega),
    single_above ζ i n (d+2) (by omega),Pi.add_apply]
  by_cases hn : n = 0
  · subst n
    by_cases hd : d = 0
    · subst d
      cases i <;> simp [single_const,actual,coefficients,source,Channel.coeff,scalar] <;> ring
    simp [single_above _ _ _ _ (Nat.pos_of_ne_zero hd),actual,coefficients,source]
  simp [single_vanish _ _ hn,actual,coefficients,hn]

lemma single_deriv {q : ℂ} (hh : HasDerivAt Y q t) (i n d) :
    HasDerivAt (fun s => single (Y s) i n d) (single q i n d) t := by
  by_cases hn : n = 0
  · subst n
    by_cases hd : d = 0
    · subst d
      simp only [single_const]
      cases i
      · exact hh
      · exact hh.star
    simp only [single_above _ _ _ _ (Nat.pos_of_ne_zero hd)]
    exact hasDerivAt_const ..
  simp only [single_vanish _ _ hn,Pi.zero_apply]
  exact hasDerivAt_const ..

end Band
end DelayedHopf
