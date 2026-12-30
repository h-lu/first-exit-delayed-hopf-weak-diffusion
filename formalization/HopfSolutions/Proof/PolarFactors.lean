module

public import HopfSolutions.Proof.LogProfile

/-! Exact normalization of amplitude and phase, with signs for the directly continued and reflected fields. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sector

open Carrier Slit Hyperbolic

variable {a : Data} {T x η χ : ℝ} {u : State} {X : Space}

def signed : Channel → ℝ → ℝ
  | .direct => id
  | .reflected => Neg.neg

def lam (a : Data) (q : ℝ) : ℂ := a.M * (1 - Complex.I * q)

def phase (a : Data) (x q s : ℝ) (z : ℂ) :=
  Complex.exp (-Complex.I * ((q+s)*a.M*x:ℝ)) * (z / (‖z‖:ℂ)) *
    Complex.exp (-Complex.I * s * Real.log ‖z‖)

def leading (a : Data) (x q s : ℝ) (z d : ℂ) :=
  Complex.I * Real.exp (q * π / 2) * phase a x q s z *
    (6*d)^(-beta s/2)

def defect (a : Data) (x q s : ℝ) (d y : ℂ) :=
  beta s / 2 * error a x d y - lam a q * d

lemma leading_ne (a : Data) (x q s : ℝ) {z d : ℂ} (hz : z ≠ 0) (hd : d ≠ 0) :
    leading a x q s z d ≠ 0 := by
  unfold leading phase
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hc := Complex.ofReal_ne_zero.mpr (Real.exp_pos (q * π / 2)).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hc)
    (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero hz hn))
      (Complex.exp_ne_zero _))) (Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by norm_num) hd)))

lemma identity (ha : a.Valid) (x q s : ℝ) {z d : ℂ} (hz : z ≠ 0) (hd : d ≠ 0) (y : ℂ) :
    Complex.exp (lam a q * time a x d) *
      (z * Complex.exp (beta s / 2 * (y - 2 * Real.log ‖z‖))) =
    leading a x q s z d * Complex.exp (defect a x q s d y) := by
  have he : z / (‖z‖:ℂ) = z * Complex.exp (-(Real.log ‖z‖:ℂ)) := by
    rw [Complex.exp_neg,← Complex.ofReal_exp,Real.exp_log (norm_pos_iff.mpr hz),div_eq_mul_inv]
  have hy : (a.M:ℂ) * a.Y = π / 2 := by
    have hr : a.M * a.Y = π / 2 := by
      rw [Data.Y]
      have hm := ha.M_pos
      field_simp
    exact_mod_cast hr
  have hid : lam a q * time a x d + beta s / 2 * (y - 2 * Real.log ‖z‖) =
      π/2 * Complex.I + ((q*π/2:ℝ):ℂ) + (-Complex.I * ((q+s)*a.M*x:ℝ)) +
      -(Real.log ‖z‖:ℂ) + (-Complex.I*s*Real.log ‖z‖) +
      Complex.log (6*d) * (-beta s/2) + defect a x q s d y := by
    unfold defect error time lam beta
    push_cast
    linear_combination (Complex.I - Complex.I^2*q) * hy - ((π:ℂ)/2*q) * Complex.I_sq
  rw [mul_left_comm,← Complex.exp_add,hid,leading,phase,he,
    Complex.cpow_def_of_ne_zero (mul_ne_zero (by norm_num) hd),Complex.ofReal_exp]
  simp only [Complex.exp_add,Complex.exp_pi_div_two_mul_I]
  ring

lemma phase_coeff (a : Data) (η χ : ℝ) (X : Space) (i : Channel) (j : Side) :
    i.coeff (polar a η χ X j) =
      phase a (tx a η X) (signed i a.p) (signed i χ) (i.coeff (Cwave a η j X)) := by
  cases i
  · rfl
  simp only [Channel.coeff,polar,phase,signed,neg_neg,Complex.norm_conj,map_mul,map_div₀,
    ← Complex.exp_conj,Complex.conj_ofReal,map_neg,Complex.conj_I]
  push_cast
  ring_nf

lemma diagonal_eq (a : Data) (η χ : ℝ) (X : Space) (d : ℂ) (i : Channel) (j : Side) :
    diagonal a η χ X d i j = leading a (tx a η X) (signed i a.p) (signed i χ)
      (i.coeff (Cwave a η j X)) d := by
  have he : i.coeff (beta χ) = beta (signed i χ) := by
    cases i
    · rfl
    simp [Channel.coeff,beta,signed]
  unfold diagonal leading
  dsimp only
  rw [he,phase_coeff]
  cases i
  · rfl
  simp only [signed,neg_mul,neg_div]

lemma time_conj (a : Data) (t : ℂ) : productTime a (conj t) = conj (productTime a t) := by
  simp only [productTime,map_div₀,map_neg,map_mul,← Complex.exp_conj,map_ofNat,Complex.conj_ofReal]

lemma factor_coeff (a : Data) (χ : ℝ) (p : LogPair u T) {t : ℂ}
    (ht : productTime a t ∈ slit T) (i : Channel) (j : Side) (hw : p.weight j = 1) :
    i.coeff (Complex.exp (a.lam * i.coeff t) * p.wave χ j (productTime a (i.coeff t))) =
      Complex.exp (lam a (signed i a.p) * t) * (i.coeff (u j) *
        Complex.exp (beta (signed i χ) / 2 * (p.ell j (productTime a t) -
          2 * Real.log ‖i.coeff (u j)‖))) := by
  cases i
  · rw [LogPair.wave,ell_zero p hw]
    rfl
  simp only [Channel.coeff,LogPair.wave,ell_zero p hw,time_conj,p.reflect _ _ ht,
    map_mul,← Complex.exp_conj,map_sub,map_div₀,map_ofNat,starRingEnd_self_apply,
    Complex.conj_ofReal,Complex.norm_conj,Data.lam,lam,beta,signed,map_add,map_one,Complex.conj_I]
  simp

lemma exact_factor (ha : a.Valid) (p : LogPair (initial a η X) T) (W : Space → Factors)
    (hW : W X = p.wave χ) {d : ℂ} (hd : d ≠ 0)
    (ht : productTime a (time a (tx a η X) d) ∈ slit T)
    (i : Channel) (j : Side) (hw : p.weight j = 1) (hz : Cwave a η j X ≠ 0) :
    let H := diagonal a η χ X d i j
    H ≠ 0 ∧ extended a W X (time a (tx a η X) d) i j / H =
      Complex.exp (defect a (tx a η X) (signed i a.p) (signed i χ) d
        (p.ell j (productTime a (time a (tx a η X) d)))) := by
  have hn : i.coeff (Cwave a η j X) ≠ 0 := by cases i <;> simp [Channel.coeff,hz]
  have hH := leading_ne a (tx a η X) (signed i a.p) (signed i χ) hn hd
  dsimp only
  rw [diagonal_eq]
  refine ⟨hH,?_⟩
  rw [extended,hW,factor_coeff a χ p ht i j hw,initial,identity ha _ _ _ hn hd]
  exact mul_div_cancel_left₀ _ hH

end Sector
end DelayedHopf
