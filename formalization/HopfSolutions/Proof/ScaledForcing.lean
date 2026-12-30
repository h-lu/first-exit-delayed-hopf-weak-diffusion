module

public import HopfSolutions.Proof.ScaledSlaveFinal

/-! Carrier residual after removing the exact quintic feedback and linearization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Scaled

open Passage Tracks Growth Spectral Carrier

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}


variable {M : ℝ}

def price (η r : ℝ) := η * amp r^5 * Field.weight η r

namespace Range
variable (h : Range η r)
include h

lemma price_pos : 0 < price η r := mul_pos (mul_pos h.ep (pow_pos h.ap _)) h.w0
lemma three_le : η * amp r^3 ≤ price η r :=
  (mul_le_mul_of_nonneg_left h.extra h.ep.le).trans_eq (by unfold price; ring)
lemma two_le : η * amp r^2 ≤ price η r :=
  (mul_le_mul_of_nonneg_left (h.a_pow (show 2 ≤ 3 by decide)) h.ep.le).trans h.three_le
lemma one_le : η * amp r ≤ price η r :=
  (mul_le_mul_of_nonneg_left (range_factors h).2 h.ep.le).trans h.three_le

lemma six_le : fraction η r^6 * amp r^3 ≤ price η r := by
  rw [show fraction η r^6 = fraction η r^4*fraction η r^2 by ring,← h.ratio]
  unfold price
  apply le_trans _ (mul_le_mul_of_nonneg_left h.w2 (mul_nonneg h.ep.le (pow_pos h.ap _).le))
  exact le_of_eq (by ring)

lemma nine_le : fraction η r^9 * amp r^3 ≤ price η r :=
  (mul_le_mul_of_nonneg_right (h.f_pow (show 6 ≤ 9 by decide)) (pow_pos h.ap _).le).trans h.six_le

lemma slave_le : amp r^2 * slaveSize η r ≤ 2*price η r := by
  have ht := (mul_le_mul_of_nonneg_right (h.f_pow (show 6 ≤ 7 by decide))
    (pow_pos h.ap 3).le).trans h.six_le
  unfold slaveSize
  linarith only [h.two_le,ht]
end Range

def nonlinear (a : Data) (η χ : ℝ) (P : Field.Packet) (J : Jet) : Jet :=
  let H := duo 1 P
  let D := part true η J-H
  betaLoad χ (cubic (H+D) - cubic H - tangent H D +
    (η:ℂ)^3 • tangent (part false η J) (part true η J) +
    tangent H (deviation a η χ P J))

lemma nonlinear_eq (hJ : Lines J) (a : Data) (η χ : ℝ) (P : Field.Packet)
    (i : Channel) (j : Side) (d : ℕ) :
    let D := duo 1 (carriers η J - P)
    let H := duo 1 P
    loadPart η χ true J i (lane i j) d =
      -i.coeff (beta χ)*cubic H i (lane i j) d +
        (-i.coeff (beta χ))*tangent H D i (lane i j) d +
        η*Field.Gp a χ P i j d + nonlinear a η χ P J i (lane i j) d := by
  let H := duo 1 P
  let D := duo 1 (carriers η J - P)
  let S := slave a η χ P
  let V := deviation a η χ P J
  have ht : part true η J - H = D + S + V := by
    unfold V deviation D H S
    rw [part_true,duo_sub]
    abel
  have hl := duo_lines 1 P
  have hd : Lines D := duo_lines _ _
  have hs : Lines S := slave_lines _ _ _ _
  have hv : Lines V := (tail_lines hJ _ _).sub hs
  have hq : tangent H (part true η J-H) = tangent H D + tangent H S + tangent H V := by
    rw [ht,tan_add hl (hd.add hs) hv,tan_add hl hd hs]
  have hg : -i.coeff (beta χ)*tangent H S i (lane i j) d = η*Field.Gp a χ P i j d := by
    unfold S H slave
    rw [tan_mul hl (duo_lines _ _),← returned]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  change loadPart _ _ _ _ _ _ _ = -i.coeff _*cubic H _ _ _ + _ + _ + _
  unfold nonlinear
  simp only [add_sub_cancel]
  rw [hq,← hg]
  simp only [loadPart,betaLoad,reaction,ite_true,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    Pi.add_apply]
  unfold H D V S
  ring


def nonlinearCost (K M : ℝ) :=
  K * (3*(4+K)^2*(4*K) + (4+K)^3 + 3*K^3 + 3*(4*K)^2*M*2)

lemma Stage.nonlinear_bound (h : Stage a b η χ t κ w r K P Q J)
    (hp : Each (bigDegree b η) w (carriers η J - P) (provisional η r))
    (hm : 0 ≤ M) (hd : Mass (bigDegree b η) w
      (deviation a η χ P J) (M * slaveSize η r)) :
    Mass (bigDegree b η) w (nonlinear a η χ P J) (nonlinearCost K M * price η r) := by
  have hv := h.base.one h.radius.le
  have hh := hv.second (h.diff hp) h.radius
  have hg := (h.even.tangent h.odd h.radius).smul ((η:ℂ)^3)
  have ht := hv.tangent hd h.radius
  apply (((hh.add hg h.radius.le).add ht h.radius.le).by_beta h.phase).mono
  have he := h.range.ep
  have hK := h.toBudget.Kpos
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg he.le,nonlinearCost,mul_assoc K]
  apply mul_le_mul_of_nonneg_left _ hK.le
  have h₁ := mul_le_mul_of_nonneg_left h.range.six_le
    (show 0 ≤ 3*(4+K)^2*(4*K) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left h.range.nine_le
    (show 0 ≤ (4+K)^3 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h.range.eta_cube
    h.range.ap.le).trans h.range.one_le) (show 0 ≤ 3*K^3 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h.range.slave_le
    (show 0 ≤ 3*(4*K)^2*M by positivity)
  unfold provisional
  linarith only [h₁,h₂,h₃,h₄]
end Scaled
end DelayedHopf
