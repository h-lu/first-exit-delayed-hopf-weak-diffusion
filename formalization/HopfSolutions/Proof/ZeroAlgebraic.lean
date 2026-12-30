module

public import HopfSolutions.Proof.ZeroMix

/-! Bounds for the algebraic subtraction on the larger disk and for its time derivative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ZeroMode

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

def correctionCost (a : Data) (L : ℝ) := (L^2+12*L^4)/‖a.Λ‖

lemma correction_nn (a : Data) (L : ℝ) : 0 ≤ correctionCost a L := by
  unfold correctionCost; positivity

lemma correction_size (hp : Each m w P (L*amp r)) (hr : Range η r) (hw : 0 ≤ w)
    (hc : ‖beta χ‖ ≤ L) (ht : Detuning a η L t)
    (hf : ∀ i, pnorm m w (forced a X i) ≤ L) (i : Channel) :
    pnorm m w (correction a η χ X t P i) ≤ correctionCost a L*η*amp r^2 := by
  have hl := (norm_nonneg _).trans hc
  rw [correction,pnorm_scale,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg hr.ep.le,
    coeff_abs,show correctionCost a L*η*amp r^2 =
      η/‖a.Λ‖*((L^2+12*L^4)*amp r^2) by unfold correctionCost; ring]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hr.ep.le (norm_nonneg _))
  apply (pnorm_add hw ..).trans
  apply (add_le_add (diagonal_le hp hr hw hc ht (hf i) i)
    (off_le hp hw hc (hf i.other) i)).trans
  unfold diagonalCost
  linarith only [show 0 ≤ L^4*amp r^2 by positivity]

lemma correctionD_size (hp : Each m w P (L*amp r)) (hq : Each m w Q (L*amp r^3))
    (hr : Range η r) (hw : 0 ≤ w) (hc : ‖beta χ‖ ≤ L) (hl : 1 ≤ L)
    (hf : ∀ i, pnorm m w (forced a X i) ≤ L) (i : Channel) :
    pnorm m w (correctionD a η χ X P Q i) ≤ correctionCost a L*η*amp r^4 := by
  have hv := (norm_nonneg _).trans hc
  rw [correctionD,pnorm_scale,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg hr.ep.le,
    coeff_abs,show correctionCost a L*η*amp r^4 =
      η/‖a.Λ‖*((L^2+12*L^4)*amp r^4) by unfold correctionCost; ring]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hr.ep.le (norm_nonneg _))
  apply (pnorm_add hw ..).trans
  apply (add_le_add ((pnorm_add hw ..).trans (add_le_add _
    (mix_le hc hw (meanD_le hp hq hw i) (hf i) i)))
    (mix_le hc hw (offD_le hp hq hw i) (hf i.other) i)).trans
    (b := L^2*amp r^4 + _ + _)
  · exact le_of_eq (by ring)
  rw [pnorm_scale,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.ep.le]
  have hs := (pow_le_one₀ hr.ep.le hr.eta (n := 2)).trans hl
  exact (mul_le_mul hs (hf i) (pnorm_nn hw _ _) hv).trans
    ((pow_two L).symm.le.trans (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hr.a1)))

end ZeroMode
end DelayedHopf
