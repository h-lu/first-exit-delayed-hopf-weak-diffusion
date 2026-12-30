module

public import HopfSolutions.Proof.ArcExceptional

/-! The zero, doubled second and high even Fourier modes on the closed arc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


def second : Modes →L[ℂ] ℂ := (2:ℂ) • atMode 2
def tail := keep {i | 4 ≤ |i|}

variable {u v : Modes}

lemma second_apply (u : Modes) : second u = 2*u 2 := rfl
lemma second_norm (u : Modes) : ‖second u‖ = 2*‖u 2‖ := by
  rw [second_apply,norm_mul]; norm_num

lemma second_le (hu : Mirror u) : ‖second u‖ ≤ ‖off u‖ := by
  have h := hu.off_coord 2
  rw [off_apply,ite_eq_left (by decide)] at h
  rw [second_norm]
  linarith

lemma tail_apply (u : Modes) (n : ℤ) :
    tail u n = if 4 ≤ |n| then u n else 0 := by simp [tail,keep_apply]

lemma tail_mirror (hu : Mirror u) : Mirror (tail u) := by
  intro n; rw [tail_apply,tail_apply,abs_neg,hu n]

lemma fourth_le (hu : Mirror u) : ‖2*u 4‖ ≤ ‖tail u‖ := by
  have h := (tail_mirror hu).coord_le (by decide : (4:ℤ) ≠ 0)
  rw [tail_apply,ite_eq_left (by decide)] at h
  rw [norm_mul,Complex.norm_ofNat]
  linarith

lemma tail_norm (u : Modes) : ‖tail u‖ ≤ ‖u‖ := keep_norm ..
lemma tail_off (u : Modes) : tail (off u) = tail u := by
  apply Arc.ext; intro n; rw [tail_apply,off_apply,tail_apply]
  split_ifs <;> first | rfl | (simp only [abs_eq_max_neg] at *; omega)

lemma tail_le (u : Modes) : ‖tail u‖ ≤ ‖off u‖ :=
  (congrArg norm (tail_off u).symm).le.trans (tail_norm _)

lemma tail_atom : tail (atom 0) = 0 := by
  apply Arc.ext; intro n; rw [tail_apply,atom_apply,Arc.zero_apply]
  split_ifs <;> first | rfl | (simp only [abs_eq_max_neg] at *; omega)

lemma low_decomp (hu : Shape 0 u) : off u = u 2 • twin 2 + tail u := by
  apply Arc.ext; intro n
  rw [off_apply,Arc.add_apply,Arc.smul_apply,twin_apply (by decide),tail_apply]
  by_cases h : 4 ≤ |n|
  · rw [ite_eq_left h,ite_eq_right (by (simp only [abs_eq_max_neg] at *; omega) : |n| ≠ 2),ite_eq_left (by (simp only [abs_eq_max_neg] at *; omega) : n ≠ 0),mul_zero,zero_add]
  by_cases he : n % 2 = 0 % 2
  · have hn : n = 0 ∨ n = 2 ∨ n = -2 := by (simp only [abs_eq_max_neg] at *; omega)
    rcases hn with rfl | rfl | rfl <;> norm_num [hu.sym 2]
  rw [hu.parity _ he,ite_eq_right (by (simp only [abs_eq_max_neg] at *; omega) : |n| ≠ 2)]
  simp

lemma off_le (hu : Shape 0 u) : ‖off u‖ ≤ ‖second u‖ + ‖tail u‖ := by
  rw [low_decomp hu,second_norm]
  apply (norm_add_le ..).trans
  rw [norm_smul,twin_norm (by decide),mul_comm]

lemma low_center (hu : Mirror u) : mul kernel0 u 0 = (2*u 0+second u)/3 := by
  rw [kernel0,map_smul,_root_.smul_apply,Arc.smul_apply,times_e₂,
    zero_sub,zero_add,hu 2,second_apply]
  ring

lemma low_second (u : Modes) :
    second (mul kernel0 u) = (2*u 0+2*second u+2*u 4)/3 := by
  rw [second_apply,kernel0,map_smul,_root_.smul_apply,Arc.smul_apply,
    times_e₂,sub_self,second_apply,show (2:ℤ)+2=4 by decide]
  ring

lemma tail_kernel : tail kernel0 = 0 := by
  apply Arc.ext; intro n
  rw [tail_apply,kernel0,Arc.smul_apply,e_square,Arc.add_apply,Arc.smul_apply,atom_apply,
    twin_apply (by decide),Arc.zero_apply]
  split_ifs <;> first | (simp only [abs_eq_max_neg] at *; omega) | norm_num

lemma tail_twin : tail (mul kernel0 (twin 2)) = (1/3:ℂ) • twin 4 := by
  apply Arc.ext; intro n
  rw [tail_apply,kernel0,map_smul,_root_.smul_apply,Arc.smul_apply,
    times_e₂,Arc.smul_apply]
  simp only [twin_apply (by decide : (0:ℤ) < 2),twin_apply (by decide : (0:ℤ) < 4)]
  split_ifs <;> first | (simp only [abs_eq_max_neg] at *; omega) | norm_num

lemma low_tail (hu : Shape 0 u) :
    ‖tail (mul kernel0 u)‖ ≤ (‖second u‖+4*‖tail u‖)/3 := by
  have he : tail (mul kernel0 u) =
      u 2 • ((1/3:ℂ) • twin 4) + tail (mul kernel0 (tail u)) := by
    conv_lhs => rw [← center_off u,center_eq,low_decomp hu]
    rw [map_add,map_smul,mul_comm' kernel0 (atom 0),mul_zero_atom,map_add,map_smul,tail_kernel,
      smul_zero,zero_add,map_add,map_smul,map_add,map_smul,tail_twin]
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,twin_norm (by decide),second_norm]
  have h := (tail_norm (mul kernel0 (tail u))).trans (mul_norm ..)
  rw [kernel0_norm] at h
  norm_num
  linarith

end Enclosure
end DelayedHopf
