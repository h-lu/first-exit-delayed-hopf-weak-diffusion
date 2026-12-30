module

public import HopfSolutions.Proof.ArcIntegral

/-! Fourier multiplication, basis shifts, and the two symmetric pairs used at the origin. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


open Wiener
variable {u v : Modes} {i j : ℤ}

lemma synth_mult (u v : Modes) : synth (mul u v) = synth u*synth v := by
  have hu := synth_coeff (summed u)
  have hv := synth_coeff (summed v)
  symm
  apply synth_recover _ (summed (mul u v))
  rw [coeff_mul (u := synth u) (v := synth v) (by rw [hu]; exact summed u) (by rw [hv]; exact summed v),hu,hv]
  rfl

lemma mul_assoc' (u v w : Modes) : mul (mul u v) w = mul u (mul v w) := by
  have h : synth (mul (mul u v) w) = synth (mul u (mul v w)) := by
    simp only [synth_mult,mul_assoc]
  apply lp.ext
  exact (synth_coeff (summed _)).symm.trans
    ((congrArg (fun f : Profile => fourierCoeff f) h).trans (synth_coeff (summed _)))

lemma mul_flip (u v w : Modes) : mul (mul u v) w = mul (mul u w) v := by
  rw [mul_assoc',mul_comm' v w,← mul_assoc']

def atom (i : ℤ) : Modes := lp.single 1 i 1

lemma atom_apply (i j : ℤ) : atom i j = if j = i then 1 else 0 := by
  simp [atom,lp.single_apply,Pi.single_apply]

lemma atom_norm (i : ℤ) : ‖atom i‖ = 1 := by
  rw [atom,lp.norm_single one_pos,norm_one]

lemma atom_shift (i : ℤ) (u : Modes) (j : ℤ) : mul (atom i) u j = u (j-i) := by
  let p : Fiber j := ⟨(i,j-i),by change i+(j-i) = j; ring⟩
  rw [mul_apply,conv_fiber,tsum_eq_single p]
  · change atom i i * u (j-i) = u (j-i)
    rw [atom_apply,ite_eq_left rfl,one_mul]
  intro q hq
  have hi : q.val.1 ≠ i := by
    intro h
    apply hq
    apply Subtype.ext
    apply Prod.ext h
    change q.val.2 = j-i
    linarith [fiber_sum q]
  rw [atom_apply,ite_eq_right hi,zero_mul]

lemma atom_mul (i j : ℤ) : mul (atom i) (atom j) = atom (i+j) := by
  apply ext
  intro n
  rw [atom_shift,atom_apply,atom_apply]
  split_ifs <;> first | rfl | omega

def twin (i : ℤ) := atom i + atom (-i)
def e := twin 1
def e₃ := twin 3

lemma twin_apply (hi : 0 < i) (j : ℤ) : twin i j = if |j| = i then 1 else 0 := by
  rw [twin,add_apply,atom_apply,atom_apply]
  rcases le_total 0 j with hj|hj
  · rw [abs_of_nonneg hj]
    split_ifs <;> first | omega | norm_num
  rw [abs_of_nonpos hj]
  split_ifs <;> first | omega | norm_num

lemma twin_norm (hi : 0 < i) : ‖twin i‖ = 2 := by
  apply le_antisymm
  · simpa [twin,atom_norm] using (norm_add_le (atom i) (atom (-i))).trans_eq
      (by rw [atom_norm,atom_norm]; norm_num : ‖atom i‖+‖atom (-i)‖ = 2)
  have hx : i ≠ -i := by omega
  have hh := (mass (twin i)).summable.sum_le_tsum {i,-i} (fun _ _ => norm_nonneg _)
  rw [Finset.sum_pair hx,twin_apply hi,twin_apply hi,abs_neg,abs_of_pos hi] at hh
  simpa [(mass _).tsum_eq,one_add_one_eq_two] using hh

lemma e_norm : ‖e‖ = 2 := twin_norm one_pos
lemma e₃_norm : ‖e₃‖ = 2 := twin_norm (by norm_num)

lemma times_e (u : Modes) (n : ℤ) : mul e u n = u (n-1) + u (n+1) := by
  simp only [e,twin,map_add,_root_.add_apply,add_apply,atom_shift,sub_neg_eq_add]

lemma times_e₂ (u : Modes) (n : ℤ) :
    mul (mul e e) u n = u (n-2)+2*u n+u (n+2) := by
  rw [mul_assoc',times_e,times_e,times_e]
  rw [show n-1-1=n-2 by omega,show n+1+1=n+2 by omega,sub_add_cancel,add_sub_cancel_right]
  ring

lemma e_cube : mul (mul e e) e = (3:ℂ) • e + e₃ := by
  apply ext
  intro n
  rw [times_e₂,add_apply,smul_apply]
  simp only [e,e₃,twin,add_apply,atom_apply]
  split_ifs <;> first | omega | norm_num

end Arc
end DelayedHopf
