module

public import HopfSolutions.Proof.ArcStep

/-! A weighted distance for the odd iteration and estimates on the other two slots of the cubic. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w z : ℂ} {u v : State} {D : ℝ} {x y t : ℝ}

structure Close (u v : State) (D : ℝ) : Prop where
  nn : 0 ≤ D
  low : ∀ i, ∀ z ∈ disk, ‖P (u i z-v i z)‖ ≤ D*‖z‖^2
  high : ∀ i, ∀ z ∈ disk, ‖Arc.high (u i z-v i z)‖ ≤ D*‖z‖^2

lemma Close.full (h : Close u v D) (hu : Ball w u) (hv : Ball w v) (i : Side)
    (hz : z ∈ disk) : ‖u i z - v i z‖ ≤ 2*(D*‖z‖^2) := by
  rw [two_mul]
  exact ((hu.shape i z hz).sub (hv.shape i z hz)).parity.bound.trans
    (add_le_add (h.low i z hz) (h.high i z hz))

lemma disk_small (hz : z ∈ disk) : Small ‖z‖ := ⟨norm_nonneg _,hz⟩

lemma Ball.delta_bound (h : Ball w u) (hw : w ∈ zone) (i : Side) (hz : z ∈ disk)
    (hx : x ∈ Icc (0:ℝ) 1) : ‖u i (x*z)-e‖ ≤ 0.153*x := by
  apply ((h.pre_delta hw i (disk_small hz) hx).val z le_rfl).trans
  linarith only [hx.1,mul_le_mul_of_nonneg_left (disk_small hz).2.le hx.1]

lemma Ball.norm_bound (h : Ball w u) (hw : w ∈ zone) (i : Side) (hz : z ∈ disk) :
    ‖u i z‖ ≤ 2.153 := by
  have ht := (h.delta_rate hw i (disk_small hz)).val z le_rfl
  unfold delta at ht
  linarith only [ht,norm_le_norm_sub_add (u i z) e,e_norm,(disk_small hz).2]

lemma pair_bound (hu : Ball w u) (hv : Ball w v) (hw : w ∈ zone) (i j : Side)
    (hz : z ∈ disk) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x+y ≤ 1) :
    ‖mul (u i (x*z)) (v j (y*z)) - mul e e‖ ≤ 0.33 := by
  have ha := hu.delta_bound hw i hz hx
  have hb := hv.delta_bound hw j hz hy
  have hc := hv.norm_bound hw j (disk_shrink hz hy)
  generalize u i (x*z) = a at *
  generalize v j (y*z) = b at *
  rw [show mul a b - mul e e = mul (a-e) b + mul e (b-e) by
    rw [map_sub,_root_.sub_apply,map_sub]; abel]
  apply (norm_add_le ..).trans
  apply (add_le_add (mul_norm ..) (mul_norm ..)).trans
  rw [e_norm]
  linarith only [mul_le_mul ha hc (norm_nonneg _) ((norm_nonneg _).trans ha),hb,hxy,hx.1,hy.1]

def coeff (L : Test) := L.a+L.b+0.66

lemma Close.slot (h : Close u v D) (hu : Ball w u) (hv : Ball w v) (L : Test)
    (i : Side) (hz : z ∈ disk) (ht : t ∈ Icc (0:ℝ) 1) {a : Modes}
    (ha : ‖a - mul e e‖ ≤ 0.33) :
    ‖L.T (mul a (u i (t*z) - v i (t*z)))‖ ≤ coeff L * (D*‖z‖^2)*t^2 := by
  have hs := disk_shrink hz ht
  have h₁ := (L.on_lin ((hu.shape i _ hs).sub (hv.shape i _ hs))).trans
    (add_le_add (mul_le_mul_of_nonneg_left (h.low i _ hs) L.ha)
      (mul_le_mul_of_nonneg_left (h.high i _ hs) L.hb))
  have h₂ := (L.op _).trans ((mul_norm ..).trans (mul_le_mul ha (h.full hu hv i hs)
    (norm_nonneg _) (by norm_num)))
  have he (d : Modes) : mul a d = linear d + mul (a-mul e e) d := by
    rw [linear,map_sub,_root_.sub_apply,add_sub_cancel]
  rw [he,map_add]
  apply (norm_add_le_of_le h₁ h₂).trans_eq
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1,coeff]
  ring

end Arc
end DelayedHopf
