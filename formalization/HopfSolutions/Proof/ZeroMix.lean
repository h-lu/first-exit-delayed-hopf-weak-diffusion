module

public import HopfSolutions.Proof.ZeroRemainder

/-! Uniform bounds for the diagonal, the cross term, and their time derivatives. -/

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

def diagonalCost (L : ℝ) := L+4*L^3

lemma mix_le (hc : ‖beta χ‖ ≤ L) (hw : 0 ≤ w) (hf : pnorm m w f ≤ B)
    (hg : pnorm m w g ≤ C) (i : Channel) :
    pnorm m w (mix χ i f g) ≤ 2*L*(B*C) := by
  rw [mix,pnorm_scale,norm_mul,norm_neg,coeff_abs,Complex.norm_ofNat]
  exact mul_le_mul (by gcongr) (prod_le hw hf hg) (pnorm_nn hw _ _)
    (by have := (norm_nonneg _).trans hc; positivity)

lemma mean_le (hp : Each m w P B) (hw : 0 ≤ w) (i : Channel) :
    pnorm m w (mean P i) ≤ 2*B^2 := by
  apply (pnorm_add hw ..).trans
  rw [two_mul,pow_two]
  exact add_le_add (prod_le hw (hp i _) (hp i.other _)) (prod_le hw (hp i _) (hp i.other _))

lemma diagonal_le (hp : Each m w P (L*amp r)) (hr : Range η r) (hw : 0 ≤ w)
    (hc : ‖beta χ‖ ≤ L) (ht : Detuning a η L t)
    (hf : pnorm m w f ≤ B) (i : Channel) :
    pnorm m w (diagonalPart a η χ t P i f) ≤ diagonalCost L*amp r^2*B := by
  apply (pnorm_add hw ..).trans
  rw [pnorm_scale]
  have hl := (norm_nonneg _).trans hc
  have hb := (pnorm_nn hw _ _).trans hf
  apply (add_le_add (mul_le_mul ht.size hf (pnorm_nn hw _ _) hl)
    (mix_le hc hw (mean_le hp hw i) hf i)).trans
  unfold diagonalCost
  linarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ hr.a1 (n := 2)) (mul_nonneg hl hb)]

lemma off_le (hp : Each m w P (L*amp r)) (hw : 0 ≤ w) (hc : ‖beta χ‖ ≤ L)
    (hf : pnorm m w f ≤ B) (i : Channel) :
    pnorm m w (offPart χ P i f) ≤ 2*L^3*amp r^2*B :=
  (mix_le hc hw (prod_le hw (hp i .plus) (hp i .minus)) hf i).trans_eq (by ring)

lemma meanD_le (hp : Each m w P B) (hq : Each m w Q C) (hw : 0 ≤ w) (i : Channel) :
    pnorm m w (meanD P Q i) ≤ 4*B*C := by
  have hv (j) : pnorm m w (pairD P Q i j) ≤ 2*B*C :=
    ((pnorm_add hw ..).trans (add_le_add (prod_le hw (hq i j) (hp i.other j))
      (prod_le hw (hp i j) (hq i.other j)))).trans_eq (by ring)
  exact ((pnorm_add hw ..).trans (add_le_add (hv .plus) (hv .minus))).trans_eq (by ring)

lemma offD_le (hp : Each m w P B) (hq : Each m w Q C) (hw : 0 ≤ w) (i : Channel) :
    pnorm m w (offD P Q i) ≤ 2*B*C :=
  ((pnorm_add hw ..).trans (add_le_add (prod_le hw (hq i .plus) (hp i .minus))
    (prod_le hw (hp i .plus) (hq i .minus)))).trans_eq (by ring)

end ZeroMode
end DelayedHopf
