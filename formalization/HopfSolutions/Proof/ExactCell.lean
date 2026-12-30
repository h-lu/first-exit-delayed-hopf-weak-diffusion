module

public import HopfSolutions.Proof.ExactResidual

/-! Boolean checks for one time cell imply the real disk test and endpoint transfer. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure.Cert

open EvenFlow


open GI

def small (i : ℕ) (k : Knot) (d : Stage) :=
  check d.x.c d.mx && check d.z.c d.mz && check d.t.c d.mt &&
  check d.g.c d.mg && check k.y.c d.my &&
  ltI (4*(d.my+(k.y.r+dg2))) (7*S) &&
  ltI (2*(d.mx+d.x.r)) S && ltI (2*(d.mz+d.z.r)) S &&
  ltI (2*(d.mt+d.t.r)) S && ltI (2*(d.mg+d.g.r)) S &&
  ltI (16*d.u) S && ltI (16*d.v) S &&
  leI (df i*(d.my+(k.y.r+dg2))) (S*d.da)

def residuals (p : Box) (i : ℕ) (k : Knot) (d : Stage) :=
  checkX i k d && checkZ p i k d && checkT p i k d && checkG i k d &&
  checkU i k.b d && checkV i k.b d

def verify (p : Box) (i : ℕ) (k : Knot) (d : Stage) (n : Knot) :=
  ltI (i:ℤ) 64 && small i k d && residuals p i (enlarged i k d) d && advances i k n d

lemma half_lt {x y : ℤ} (h : ltI (2*(x+y)) S = true) : lin x+lin y < 1/2 := by
  have he := lt_lin h
  rw [lin_mul,lin_add,lin_S] at he
  push_cast at he
  linarith only [he]

lemma tail_lt {x : ℤ} (h : ltI (16*x) S = true) : lin x < 1/16 := by
  have he := lt_lin h
  rw [lin_mul,lin_S] at he
  push_cast at he
  linarith only [he]

variable {i : ℕ} {k n : Knot} {d : Stage} {p : Box}

lemma test_ok (hi : i < 64) (hs : small i k d = true)
    (hr : residuals p i (enlarged i k d) d = true) :
    Test p.read (cell i) k.read d.read := by
  simp only [small,Bool.and_eq_true_iff,and_assoc] at hs
  simp only [residuals,Bool.and_eq_true_iff,and_assoc] at hr
  obtain ⟨mx,mz,mt,mg,my,sy,sx,sz,st,sg,su,sv,da⟩ := hs
  obtain ⟨hx,hz,ht,hg,hu,hv⟩ := hr
  refine ⟨check_lin mx,check_lin mz,check_lin mt,?_,half_lt sx,half_lt sz,half_lt st,
    (add_le_add (check_lin mg) le_rfl).trans_lt (half_lt sg),tail_lt su,tail_lt sv,?_,
    ?_,?_,?_,?_,?_,?_⟩
  · have he := lt_lin sy
    rw [lin_mul,lin_add,lin_add,dg2_eq i,lin_mul,lin_S] at he
    push_cast at he
    exact lt_of_le_of_lt (add_le_add (check_lin my) le_rfl) (by
      change lin d.my+(lin k.y.r+(cell i).dg/2) < 7/4
      linarith only [he])
  · have he := le_quad da
    rw [quad_mul,df_eq,lin_add,lin_add,dg2_eq i,quad_S] at he
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add (check_lin my) le_rfl)
      (valid hi).df_nn) he
  · rw [← enlarged_eq]; exact checkX_ok hx
  · rw [← enlarged_eq]; exact checkZ_ok hz
  · rw [← enlarged_eq]; exact checkT_ok ht
  · rw [← enlarged_eq]; exact checkG_ok hg
  · rw [← enlarged_eq]; exact checkU_ok hu
  rw [← enlarged_eq]; exact checkV_ok hv

lemma verify_ok (h : verify p i k d n = true) :
    Pass p.read (lin (tick (i+1))) k.read (lin (tick i)) n.read := by
  simp only [verify,Bool.and_eq_true_iff,and_assoc] at h
  obtain ⟨hi,hs,hr,ha⟩ := h
  have hi' : i < 64 := by
    have he : (i:ℤ) < 64 := of_decide_eq_true hi
    exact_mod_cast he
  intro w a s hp hk
  exact (test_ok hi' hs hr).pass (advances_ok ha) (valid hi') s hp hk

end Enclosure.Cert
end DelayedHopf
