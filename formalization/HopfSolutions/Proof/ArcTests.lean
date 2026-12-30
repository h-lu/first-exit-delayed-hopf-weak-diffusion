module

public import HopfSolutions.Proof.ArcSlope

/-! Uniform estimates for the two projections of an odd response. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


structure Test where
  T : Modes →L[ℂ] Modes
  a : ℝ
  b : ℝ
  m : ℝ
  l : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  op : ∀ u, ‖T u‖ ≤ ‖u‖
  on_lin : ∀ {u}, Shape 1 u → ‖T (linear u)‖ ≤ a*‖P u‖+b*‖high u‖
  on_base : ‖T base‖ ≤ m
  on_ls : ∀ {w}, w ∈ zone → ∀ i, ‖T (ls w i)‖ ≤ l

def fundamental : Test where
  T := P
  a := 3
  b := 1
  m := 2
  l := 2*0.02085
  ha := by norm_num
  hb := zero_le_one
  op := P_norm
  on_lin h := by rw [one_mul]; exact lin_low h
  on_base := by rw [base_P,e_norm]
  on_ls := ls_P

def tailTest : Test where
  T := high
  a := 1
  b := 4
  m := 2/3
  l := 2*0.044
  ha := zero_le_one
  hb := by norm_num
  op := high_norm
  on_lin h := by rw [one_mul]; exact lin_high h
  on_base := by rw [base_high,norm_smul,e₃_norm,norm_div,norm_one,Complex.norm_ofNat]; norm_num
  on_ls := ls_high

variable {w : ℂ} {r a b c d : ℝ} {f : ℂ → Modes}

lemma Test.on_slope (L : Test) (hw : w ∈ zone) (i : Side)
    {p : Plane} (hp : p ∈ triangle) : ‖L.T (localSlope w i p)‖ ≤ L.l := by
  rw [localSlope,map_add,map_add,map_smul,map_smul,map_smul]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) le_rfl).trans
  rw [norm_smul,norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hp.1, Real.norm_of_nonneg hp.2.1,Real.norm_of_nonneg hp.2.2]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (L.on_ls hw i) hp.1)
    (mul_le_mul_of_nonneg_left (L.on_ls hw i) hp.2.1))
    (mul_le_mul_of_nonneg_left (L.on_ls hw i.other) hp.2.2)).trans_eq (by unfold part; ring)

lemma Rate.proj (h : Rate r f a b) (L : Test) :
    Rate r (fun z => L.T (f z)) a b := by
  simpa only [one_mul] using h.map L.T zero_le_one (fun x => by rw [one_mul]; exact L.op x)

lemma Rate.lin (h : Rate r (fun z => P (f z)) a b)
    (k : Rate r (fun z => high (f z)) c d) (L : Test)
    (hf : ∀ z, ‖z‖ ≤ r → Shape 1 (f z)) :
    Rate r (fun z => L.T (linear (f z))) (L.a*a+L.b*c) (L.a*b+L.b*d) := by
  refine ⟨fun z hz => (L.on_lin (hf z hz)).trans (add_le_add
    (mul_le_mul_of_nonneg_left (h.val _ hz) L.ha) (mul_le_mul_of_nonneg_left (k.val _ hz) L.hb)),
    fun z hz v hv => ?_⟩
  rw [← map_sub,linear,linear,← map_sub,add_mul,mul_assoc,mul_assoc]
  apply (L.on_lin ((hf _ hz).sub (hf _ hv))).trans
  rw [map_sub,map_sub]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.diff _ hz _ hv) L.ha)
    (mul_le_mul_of_nonneg_left (k.diff _ hz _ hv) L.hb)

lemma Rate.whole (h : Rate r (fun z => P (f z)) a b)
    (k : Rate r (fun z => high (f z)) c d)
    (hf : ∀ z, ‖z‖ ≤ r → Shape 1 (f z)) :
    Rate r f (a+c) (b+d) :=
  (h.add k).congr fun z hz => (hf z hz).parity.split.symm

end Arc
end DelayedHopf
