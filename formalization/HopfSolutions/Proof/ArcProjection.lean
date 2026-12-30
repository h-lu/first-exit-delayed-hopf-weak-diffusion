module

public import HopfSolutions.Proof.ArcSymmetry

/-! Projection estimates. The fundamental component is measured in the norm of a single coefficient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {u v : Modes} {i : ℤ}

lemma Mirror.coord_le (hu : Mirror u) (hi : i ≠ 0) : ‖u i‖ ≤ ‖u‖/2 := by
  have hx : i ≠ -i := by omega
  have hh := (mass u).summable.sum_le_tsum {i,-i} (fun _ _ => norm_nonneg _)
  rw [Finset.sum_pair hx,hu,(mass u).tsum_eq] at hh
  linarith

lemma Shape.coord_le (hu : Shape 1 u) (i : ℤ) : ‖u i‖ ≤ ‖u‖/2 := by
  rcases eq_or_ne i 0 with rfl|h
  · rw [hu.parity _ (by decide),norm_zero]
    positivity
  exact hu.sym.coord_le h

lemma Mirror.project (hu : Mirror u) : P u = (u 1) • e := by
  apply ext
  intro i
  rw [P_apply,smul_apply,e,twin_apply one_pos]
  split_ifs with h
  · rw [mul_one]
    rcases le_total 0 i with hi|hi
    · rw [abs_of_nonneg hi] at h
      rw [h]
    rw [abs_of_nonpos hi] at h
    exact (hu i).symm.trans (by rw [h])
  rw [mul_zero]

lemma Mirror.P_norm (hu : Mirror u) : ‖P u‖ = 2*‖u 1‖ := by
  rw [hu.project,norm_smul,e_norm,mul_comm]

lemma Kind.split (hu : Kind 1 u) : P u + high u = u := by
  apply ext
  intro i
  rw [add_apply,P_apply,high_apply]
  rcases le_total 0 i with h|h
  · rw [abs_of_nonneg h]
    split_ifs <;> first | omega | simp
    exact (hu i (by omega)).symm
  rw [abs_of_nonpos h]
  split_ifs <;> first | omega | simp
  exact (hu i (by omega)).symm

lemma Shape.decomp (hu : Shape 1 u) : (u 1) • e + Arc.high u = u := by
  rw [← hu.sym.project,hu.parity.split]

lemma Kind.bound (hu : Kind 1 u) : ‖u‖ ≤ ‖P u‖ + ‖high u‖ :=
  (congrArg norm hu.split.symm).le.trans (norm_add_le _ _)

lemma P_e : P e = e := by rw [shape_e.sym.project,e,twin_apply one_pos]; norm_num
lemma P_twin (hi : 1 < i) : P (twin i) = 0 := by
  rw [(twin_shape (by omega : 0 < i)).sym.project,twin_apply (by omega)]
  simp [ne_of_lt hi]
lemma P_e₃ : P e₃ = 0 := P_twin (by decide)

lemma high_e : high e = 0 := by simpa [P_e] using shape_e.parity.split
lemma high_twin (hi : 3 ≤ i) : high (twin i) = twin i := by
  apply ext
  intro n
  rw [high_apply,twin_apply (by omega)]
  split_ifs <;> first | rfl | omega

lemma high_e₃ : high e₃ = e₃ := high_twin le_rfl

def linear (u : Modes) := mul (mul e e) u

lemma lin_norm (u : Modes) : ‖linear u‖ ≤ 4*‖u‖ := by
  apply (mul_norm ..).trans
  have h := mul_norm e e
  rw [e_norm] at h
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

lemma lin_high (hu : Shape 1 u) :
    ‖high (linear u)‖ ≤ ‖P u‖ + 4*‖high u‖ := by
  have he : linear u = (u 1) • ((3:ℂ) • e + e₃) + linear (high u) := by
    conv_lhs => rw [← hu.decomp]
    rw [linear,map_add,map_smul,e_cube]
    rfl
  rw [he,map_add,map_smul,map_add,map_smul,high_e,smul_zero,zero_add,high_e₃]
  apply (norm_add_le ..).trans
  rw [norm_smul,e₃_norm,hu.sym.P_norm,mul_comm ‖u 1‖]
  exact add_le_add le_rfl ((high_norm _).trans (lin_norm _))

lemma lin_low (hu : Shape 1 u) : ‖P (linear u)‖ ≤ 3*‖P u‖+‖high u‖ := by
  have hv := (shape_e.conv shape_e).conv hu
  have h₁ : linear u 1 = 3*u 1+high u 3 := by
    rw [linear,times_e₂,show (1:ℤ)-2 = -1 by decide,hu.sym,show (1:ℤ)+2 = 3 by decide,high_apply]
    norm_num
    ring
  rw [show ‖P (linear u)‖ = 2*‖linear u 1‖ from hv.sym.P_norm,h₁,hu.sym.P_norm]
  have h₂ := norm_add_le (3*u 1) (high u 3)
  rw [norm_mul,Complex.norm_ofNat] at h₂
  linarith only [h₂,hu.high.coord_le 3]

lemma lin_e₃ : linear e₃ = e + (2:ℂ) • e₃ + twin 5 := by
  simp only [linear,e,e₃,twin,map_add,_root_.add_apply,atom_mul]
  norm_num
  simp only [two_smul]
  ac_rfl

end Arc
end DelayedHopf
