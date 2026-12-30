module

public import HopfSolutions.Proof.ArcComponents

/-! Component estimates for the products in the arcsine average. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


structure KTest where
  T : Modes →L[ℂ] Modes
  a : ℝ
  k : ℝ
  ha : 0 ≤ a
  hk : 0 ≤ k
  on_base : ‖T (mul e e)‖ ≤ 2
  on_e : ∀ {u}, Shape 1 u → ‖T (mul e u)‖ ≤ ‖P u‖+a*‖high u‖
  on_mul : ∀ {u}, Shape 1 u → ∀ v, ‖T (mul u v)‖ ≤ k*‖u‖*‖v‖

def cenTest : KTest where
  T := center
  a := 0
  k := 1/2
  ha := le_rfl
  hk := by norm_num
  on_base := by rw [center_norm,square_zero,Complex.norm_ofNat]
  on_e h := by simpa only [zero_mul,add_zero] using central_shift h
  on_mul h v := by
    rw [center_norm,one_div,inv_mul_eq_div]
    exact mul_coord_le v h.coord_le _

def offTest : KTest where
  T := off
  a := 2
  k := 1
  ha := by norm_num
  hk := zero_le_one
  on_base := by rw [off_square,twin_norm (by decide)]
  on_e h := off_shift h
  on_mul _ v := by rw [one_mul]; exact (off_norm _).trans (mul_norm ..)

variable {r a b c d : ℝ} {f g : ℂ → Modes}

lemma Rate.left_e (h : Rate r (fun z => P (f z)) a b)
    (h' : Rate r (fun z => high (f z)) c d) (L : KTest)
    (hs : ∀ z, ‖z‖ ≤ r → Shape 1 (f z)) :
    Rate r (fun z => L.T (mul e (f z))) (a+L.a*c) (b+L.a*d) := by
  refine ⟨fun z hz => (L.on_e (hs _ hz)).trans (add_le_add (h.val z hz)
    (mul_le_mul_of_nonneg_left (h'.val z hz) L.ha)),fun z hz v hv => ?_⟩
  rw [← map_sub,← map_sub,add_mul,mul_assoc]
  apply (L.on_e ((hs z hz).sub (hs v hv))).trans
  rw [map_sub,map_sub]
  exact add_le_add (h.diff z hz v hv) (mul_le_mul_of_nonneg_left (h'.diff z hz v hv) L.ha)

lemma Rate.kt (h : Rate r f a b) (h' : Rate r g c d) (L : KTest)
    (hr : 0 ≤ r) (hs : ∀ z, ‖z‖ ≤ r → Shape 1 (f z)) :
    Rate r (fun z => L.T (mul (f z) (g z))) (L.k*a*c) (L.k*b*c+L.k*a*d) := by
  have ha := h.value_nonneg hr
  have hk := L.hk
  refine ⟨fun z hz => (L.on_mul (hs z hz) _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (h.val z hz) hk) (h'.val z hz) (norm_nonneg _)
      (by positivity)),fun z hz v hv => ?_⟩
  rw [← map_sub,show mul (f z) (g z)-mul (f v) (g v) =
      mul (f z-f v) (g z)+mul (f v) (g z-g v) by
    rw [map_sub,_root_.sub_apply,map_sub]; abel,map_add]
  have hu := (norm_nonneg _).trans (h.diff z hz v hv)
  apply (norm_add_le ..).trans
  apply (add_le_add (L.on_mul ((hs z hz).sub (hs v hv)) _)
    (L.on_mul (hs v hv) _)).trans
  exact (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (h.diff z hz v hv) hk)
      (h'.val z hz) (norm_nonneg _) (mul_nonneg hk hu))
    (mul_le_mul (mul_le_mul_of_nonneg_left (h.val v hv) hk)
      (h'.diff z hz v hv) (norm_nonneg _) (by positivity))).trans_eq (by ring)

end Arc
end DelayedHopf
