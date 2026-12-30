module

public import HopfSolutions.Proof.LapPrimitive

/-! Inverse transforms of the two integrated even remainders. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Bromwich

open Emission

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup G] [NormedSpace ℂ G]
variable [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {a : Data} {b : Setup} {Y : Inner} {k x y t r s u v α γ δ ε B C K D M L : ℝ}
variable {z w c : ℂ} {n : ℤ} {F : ℂ → E} {f : ℝ → E} {A : ℂ → Modes} {P Q : Spectrum}

def divided (A : ℂ → Modes) (c z : ℂ) := z⁻¹ • (A z - pureMode c)
def integralField (k : ℝ) (A : ℂ → Modes) (c : ℂ) := recover k (divided A c)

lemma admissible_even (hk : 1 < k) (hb : 0 < B)
    (hd : ∀ z : ℂ, k < z.re → DifferentiableAt ℂ A z)
    (he : ∀ z : ℂ, k < z.re → ‖A z-pureMode c‖ ≤ B/‖z‖^(2/3:ℝ)) :
    Admissible k B (divided A c) := by
  have hp := zero_lt_one.trans hk
  refine ⟨hp,hb.le,?_,?_⟩
  · intro z hz
    exact (differentiableAt_id.inv (right_ne (hp.trans hz))).smul
      ((hd z hz).sub_const _)
  intro z hz
  have hu := (hk.trans hz).le.trans (Complex.re_le_norm z)
  have ht := zero_lt_one.trans_le hu
  rw [divided,norm_smul,norm_inv]
  apply (mul_le_mul_of_nonneg_left (he z hz) (by positivity : 0 ≤ ‖z‖⁻¹)).trans
  rw [← div_eq_inv_mul,div_div,← Real.rpow_add_one ht.ne']
  exact div_le_div_of_nonneg_left hb.le (Real.rpow_pos_of_pos ht _)
    (Real.rpow_le_rpow_of_exponent_le hu (by norm_num))

lemma soft (hb : 0 < B) (hx : 1 ≤ x) : B/x ≤ B/x^(2/3:ℝ) :=
  div_le_div_of_nonneg_left hb.le (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _)
    (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (2/3:ℝ) ≤ 1))

lemma even_parity (ha : Admissible k B (divided A c))
    (he : ∀ z : ℂ, k < z.re → A z n = 0) (hn : Odd n) (hx : 0 ≤ x) :
    integralField k A c x n = 0 := by
  rcases hx.eq_or_lt with rfl|hx
  · rw [integralField,ha.support le_rfl,Arc.zero_apply]
  apply (ha.pair.map (Arc.atMode n)).zero _ hx
  intro z hz
  have hn' : n ≠ 0 := by obtain ⟨j,hj⟩ := hn; omega
  simp [divided,pureMode_apply,he z hz,hn']

namespace Model
variable (m : Model a b Y B)
include m

lemma admH : Admissible b.Kstar (B+B) (divided Y.H (Y.input a .direct)) := by
  apply admissible_even m.room (add_pos m.pos m.pos) (fun _ hz => m.analytic (by simp) hz)
  intro z hz
  have h := m.shape z hz.le
  refine (norm_sub_le_norm_sub_add_norm_sub _ (pureMode (Y.H z 0)) _).trans ?_
  rw [add_div]
  refine add_le_add (h.evenH.trans (soft m.pos h.large)) ?_
  rw [show pureMode (Y.H z 0)-pureMode (Y.input a .direct) =
      pureMode (Y.H z 0-Y.input a .direct) by rw [pureMode,pureMode,pureMode,sub_smul],
    pureMode_norm]
  exact h.central

lemma admK : Admissible b.Kstar B (divided Y.K (Y.input a .reflected)) := by
  apply admissible_even m.room m.pos (fun _ hz => m.analytic (by simp) hz)
  intro z hz
  have h := m.shape z hz.le
  exact h.evenK.trans (soft m.pos h.large)

end Model

end Bromwich
end DelayedHopf
