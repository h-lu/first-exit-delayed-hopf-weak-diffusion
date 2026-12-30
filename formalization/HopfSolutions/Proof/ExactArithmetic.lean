module

public import HopfSolutions.Proof.EnclosureArc

/-! Two fixed integer scales for exact real inequalities and complex residuals. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure.Cert

open EvenFlow


def S : ℤ := 8053063680
def lin (x : ℤ) : ℝ := (x:ℝ)/8053063680
def quad (x : ℤ) : ℝ := (x:ℝ)/(8053063680*8053063680)

lemma lin_S : lin S = 1 := by norm_num [lin,S]
lemma lin_zero : lin 0 = 0 := by simp [lin]
lemma lin_add (x y : ℤ) : lin (x+y) = lin x + lin y := by simp [lin,add_div]
lemma lin_sub (x y : ℤ) : lin (x-y) = lin x - lin y := by simp [lin,sub_div]
lemma lin_neg (x : ℤ) : lin (-x) = -lin x := by simp [lin,neg_div]
lemma lin_abs (x : ℤ) : lin |x| = |lin x| := by norm_num [lin,abs_div]
lemma lin_mul (x y : ℤ) : lin (x*y) = (x:ℝ)*lin y := by simp [lin,mul_div_assoc]
lemma quad_add (x y : ℤ) : quad (x+y) = quad x + quad y := by simp [quad,add_div]
lemma quad_sub (x y : ℤ) : quad (x-y) = quad x - quad y := by simp [quad,sub_div]
lemma quad_mul (x y : ℤ) : quad (x*y) = lin x*lin y := by
  unfold quad lin; push_cast; ring
lemma quad_scale (x y : ℤ) : quad (x*y) = (x:ℝ)*quad y := by simp [quad,mul_div_assoc]
lemma quad_S (x : ℤ) : quad (S*x) = lin x := by rw [quad_mul,lin_S,one_mul]

def leI (a b : ℤ) : Bool := decide (a ≤ b)
def ltI (a b : ℤ) : Bool := decide (a < b)

lemma le_lin {x y : ℤ} (h : leI x y = true) : lin x ≤ lin y := by
  have hh : x ≤ y := of_decide_eq_true h
  unfold lin; gcongr
lemma le_quad {x y : ℤ} (h : leI x y = true) : quad x ≤ quad y := by
  have hh : x ≤ y := of_decide_eq_true h
  unfold quad; gcongr
lemma lt_lin {x y : ℤ} (h : ltI x y = true) : lin x < lin y := by
  have hh : x < y := of_decide_eq_true h
  unfold lin; gcongr

structure GI where
  re : ℤ
  im : ℤ

namespace GI

def add (a b : GI) : GI := ⟨a.re+b.re,a.im+b.im⟩
def sub (a b : GI) : GI := ⟨a.re-b.re,a.im-b.im⟩
def times (k : ℤ) (a : GI) : GI := ⟨k*a.re,k*a.im⟩
def prod (a b : GI) : GI := ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩
def real (x : ℤ) : GI := ⟨x,0⟩

def val (z : GI) : ℂ := ⟨lin z.re,lin z.im⟩
def val2 (z : GI) : ℂ := ⟨quad z.re,quad z.im⟩

lemma val_real (x : ℤ) : (real x).val = (lin x:ℂ) := by
  apply Complex.ext <;> simp [real,val,lin_zero]
lemma val_add (z w : GI) : (add z w).val = z.val+w.val := by
  apply Complex.ext <;> simp [val,add,lin_add]
lemma val_sub (z w : GI) : (sub z w).val = z.val-w.val := by
  apply Complex.ext <;> simp [val,sub,lin_sub]
lemma val_times (k : ℤ) (z : GI) : (times k z).val = (k:ℂ)*z.val := by
  apply Complex.ext <;> simp [val,times,lin_mul]
lemma val2_add (z w : GI) : (add z w).val2 = z.val2+w.val2 := by
  apply Complex.ext <;> simp [val2,add,quad_add]
lemma val2_sub (z w : GI) : (sub z w).val2 = z.val2-w.val2 := by
  apply Complex.ext <;> simp [val2,sub,quad_sub]
lemma val2_times (k : ℤ) (z : GI) : (times k z).val2 = (lin k:ℂ)*z.val := by
  apply Complex.ext <;> simp [val,val2,times,quad_mul]
lemma val2_scale (k : ℤ) (z : GI) : (times k z).val2 = (k:ℂ)*z.val2 := by
  apply Complex.ext <;> simp [val2,times,quad_scale]
lemma val2_S (z : GI) : (times S z).val2 = z.val := by
  rw [val2_times,lin_S,Complex.ofReal_one,one_mul]
lemma val2_prod (z w : GI) : (prod z w).val2 = z.val*w.val := by
  apply Complex.ext <;> simp [val,val2,prod,quad_add,quad_sub,quad_mul]

def check (z : GI) (r : ℤ) : Bool :=
  leI 0 r && leI (z.re*z.re+z.im*z.im) (r*r)

lemma check_lin {z : GI} {r : ℤ} (h : check z r = true) : ‖z.val‖ ≤ lin r := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  have h0 := le_lin ha
  rw [lin_zero] at h0
  apply le_of_sq_le_sq _ h0
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq]
  simpa only [val,quad_add,quad_mul] using! le_quad hb

lemma check_quad {z : GI} {r : ℤ} (h : check z r = true) : ‖z.val2‖ ≤ quad r := by
  have he : z.val2 = (8053063680:ℂ)⁻¹*z.val := by
    apply Complex.ext <;> norm_num [val2,val,quad,lin] <;> ring
  rw [he,norm_mul,norm_inv,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (check_lin h) (by positivity)).trans_eq (by
    unfold lin quad; ring)

end GI

end Enclosure.Cert
end DelayedHopf
