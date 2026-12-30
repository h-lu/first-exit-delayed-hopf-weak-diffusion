module

public import HopfSolutions.Proof.ArcOddUnique

/-! Splitting an even spectrum into the center coefficient and the nonzero modes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


open Wiener
variable {u v : Modes} {B : ℝ}

def center := keep {0}
def off := keep {i | i ≠ 0}

lemma center_apply (u : Modes) (i : ℤ) : center u i = if i = 0 then u i else 0 := by
  simp [center,keep_apply]

lemma off_apply (u : Modes) (i : ℤ) : off u i = if i ≠ 0 then u i else 0 := by
  simp [off,keep_apply]

lemma center_eq (u : Modes) : center u = (u 0) • atom 0 := by
  apply ext; intro n
  rw [center_apply,smul_apply,atom_apply]
  split_ifs <;> simp_all

lemma center_norm (u : Modes) : ‖center u‖ = ‖u 0‖ := by
  rw [center_eq,norm_smul,atom_norm,mul_one]

lemma off_norm (u : Modes) : ‖off u‖ ≤ ‖u‖ := keep_norm ..
lemma center_off (u : Modes) : center u + off u = u := by
  apply ext; intro i
  rw [add_apply,center_apply,off_apply]
  split_ifs <;> simp_all

lemma off_atom (i : ℤ) (hi : i ≠ 0) : off (atom i) = atom i := by
  apply ext; intro n
  rw [off_apply,atom_apply]
  split_ifs <;> simp_all
lemma off_zero : off (atom 0) = 0 := by
  apply ext; intro n
  rw [off_apply,atom_apply,zero_apply]
  split_ifs <;> simp_all
lemma off_twin {i : ℤ} (hi : i ≠ 0) : off (twin i) = twin i := by
  rw [twin,map_add,off_atom i hi,off_atom (-i) (neg_ne_zero.mpr hi)]

lemma mul_zero_atom (u : Modes) : mul (atom 0) u = u := by
  apply ext; intro n; rw [atom_shift,sub_zero]

lemma e_square : mul e e = (2:ℂ) • atom 0 + twin 2 := by
  simp only [e,twin,map_add,_root_.add_apply,atom_mul,two_smul]
  norm_num
  abel

lemma square_zero : mul e e 0 = 2 := by simp [e_square,atom_apply,twin_apply (by decide : (0:ℤ)<2)]
lemma off_square : off (mul e e) = twin 2 := by
  rw [e_square,map_add,map_smul,off_zero,smul_zero,zero_add,off_twin (by decide)]

def fiberEquiv (n : ℤ) : ℤ ≃ Fiber n where
  toFun i := ⟨(n-i,i),sub_add_cancel ..⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext; refine Prod.ext ?_ rfl
    change n-p.val.2 = p.val.1
    linarith only [fiber_sum p]

lemma mul_coord_le (v : Modes) (h : ∀ i, ‖u i‖ ≤ B) (n : ℤ) :
    ‖mul u v n‖ ≤ B*‖v‖ := by
  have hh : HasSum (fun i => u (n-i)*v i) (mul u v n) :=
    (fiberEquiv n).hasSum_iff.mpr (mult_sum u v n)
  exact hh.norm_le_of_bounded ((mass v).mul_left B)
    (fun i => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h _) (norm_nonneg _))

lemma Mirror.off_sym (hu : Mirror u) : Mirror (off u) := by
  intro i; simp only [off_apply,neg_ne_zero,hu i]

lemma Mirror.off_coord (hu : Mirror u) (n : ℤ) : ‖off u n‖ ≤ ‖off u‖/2 := by
  by_cases h : n = 0
  · simp [off_apply,h]; positivity
  exact hu.off_sym.coord_le h


lemma central_shift (hu : Shape 1 u) : ‖center (mul e u)‖ ≤ ‖P u‖ := by
  rw [center_norm,times_e,zero_sub,zero_add,hu.sym,hu.sym.P_norm,two_mul]
  exact norm_add_le ..

lemma off_shift (hu : Shape 1 u) : ‖off (mul e u)‖ ≤ ‖P u‖+2*‖high u‖ := by
  have he : mul e u = u 1 • mul e e + mul e (high u) := by
    conv_lhs => rw [← hu.decomp]
    rw [map_add,map_smul]
  rw [he,map_add,map_smul,off_square]
  apply (norm_add_le ..).trans
  rw [norm_smul,twin_norm (by decide),hu.sym.P_norm,mul_comm ‖u 1‖]
  exact add_le_add le_rfl ((off_norm _).trans ((mul_norm ..).trans_eq (by rw [e_norm])))

lemma norm_split (u : Modes) : ‖u‖ = ‖u 0‖ + ‖off u‖ := by
  have h := mass u
  rw [← center_norm]
  apply h.unique
  apply ((mass (center u)).add (mass (off u))).congr
  intro s
  apply Finset.sum_congr rfl
  intro i _
  simp only [center_apply,off_apply]
  split_ifs <;> simp_all

end Arc
end DelayedHopf
