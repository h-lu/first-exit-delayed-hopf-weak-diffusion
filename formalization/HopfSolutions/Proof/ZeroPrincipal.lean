module

public import HopfSolutions.Proof.ZeroLeft

/-! Identification of the complex exponent 2β/3 and the disk norm of the diagonal error. -/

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

def principal (χ : ℝ) (z : ℂ) := (2*beta χ/3)/z

lemma exact_mean (hd : Field.Diag v z) (i : Channel) :
    mean (constant v) i = Taylor.flat (-1/(6*z) + -1/(6*z)) := by
  rw [← hd i .plus]
  have hh : Field.pair v i .plus = Field.pair v i .minus := by rw [hd,hd]
  conv_rhs => arg 1; rhs; rw [hh]
  apply series_inj
  simp only [mean,series_plus,Field.pairP,series_times,constant,series_const,
    Field.pair,map_add,map_mul]

lemma exact_mix (hd : Field.Diag v z) (χ : ℝ) (f : Field.Series) :
    mix χ .direct (mean (constant v) .direct) f = principal χ z • f := by
  rw [exact_mean hd,mix,left_const,smul_smul]
  congr 1
  change -2*beta χ * _ = _
  unfold principal
  ring

lemma pair_change (hw : 0 ≤ w) (hp : Each m w P B) (hq : Each m w Q B)
    (hh : Each m w (P-Q) C) (i : Channel) (j : Side) :
    pnorm m w (Field.pairP P i j - Field.pairP Q i j) ≤ 2*B*C := by
  have he : Field.pairP P i j - Field.pairP Q i j =
      Rebuild.times ((P-Q) i j) (P i.other j) + Rebuild.times (Q i j) ((P-Q) i.other j) := by
    apply series_inj
    simp only [Field.pairP,Pi.sub_apply,series_times,series_plus,series_minus]
    ring
  rw [he]
  exact ((pnorm_add hw ..).trans (add_le_add (prod_le hw (hh i j) (hp i.other j))
    (prod_le hw (hq i j) (hh i.other j)))).trans_eq (by ring)

lemma mean_change (hw : 0 ≤ w) (hp : Each m w P B) (hq : Each m w Q B)
    (hh : Each m w (P-Q) C) (i : Channel) :
    pnorm m w (mean P i - mean Q i) ≤ 4*B*C := by
  rw [mean,mean,add_sub_add_comm]
  exact ((pnorm_add hw ..).trans (add_le_add (pair_change hw hp hq hh i .plus)
    (pair_change hw hp hq hh i .minus))).trans_eq (by ring)

lemma mix_change (hd : Field.Diag v z) (χ : ℝ) (f : Field.Series) (P : Field.Packet) :
    mix χ .direct (mean P .direct) f - principal χ z • f =
      mix χ .direct (mean P .direct - mean (constant v) .direct) f := by
  rw [← exact_mix hd]
  apply series_inj
  simp only [mix,series_scale,series_times,series_minus]
  ring


def variationCost (H : ℝ) := H + 8*H^3

lemma principal_error (h : Central η χ r w H z v m P)
    (hh : ‖shift a η t‖ ≤ H) (f : Field.Series) :
    pnorm m w (diagonalPart a η χ t P .direct f - principal χ z • f) ≤
      variationCost H*(weight η w r/r)*pnorm m w f := by
  rw [diagonalPart,add_sub_assoc,mix_change h.diag]
  have hw := h.radius.le
  have hg := pnorm_nn hw m f
  apply (pnorm_add hw ..).trans
  rw [pnorm_scale]
  apply (add_le_add (mul_le_mul_of_nonneg_right hh hg) (mix_le h.phase hw
    (mean_change hw h.model h.ref h.change .direct) (le_refl (pnorm m w f)) .direct)).trans
  have hp := h.range.rp
  have ht := mul_le_mul_of_nonneg_right (weight_unit h.range hw) (mul_nonneg h.kp.le hg)
  have he : 4*(H*amp r)*(H*amp r*weight η w r) = 4*H^2*(weight η w r/r) := by
    rw [show 4*(H*amp r)*(H*amp r*weight η w r) = 4*H^2*(weight η w r*amp r^2)
      by ring,amp_sq hp,div_eq_mul_inv]
  rw [he,variationCost]
  linarith only [ht]
end ZeroMode
end DelayedHopf
