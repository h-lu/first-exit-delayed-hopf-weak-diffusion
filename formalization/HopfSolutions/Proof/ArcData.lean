module

public import HopfSolutions.Proof.ArcProjection

/-! An open parameter neighborhood of both the closed arc and its reflection. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


open Complex
variable {w z : ℂ} {p : ℝ}

def zone := {w : ℂ | ‖w‖ < 1.0001 ∧ ‖1+w‖ < 1.415}
def disk := {z : ℂ | ‖z‖ < 1.0001}

lemma zone_open : IsOpen zone := (isOpen_lt continuous_norm continuous_const).inter
  (isOpen_lt (continuous_const.add continuous_id).norm continuous_const)
lemma disk_open : IsOpen disk := isOpen_lt continuous_norm continuous_const

lemma disk_shrink (hz : z ∈ disk) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (t:ℂ)*z ∈ disk := by
  change ‖_‖ < _
  rw [norm_mul,norm_real,Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz

lemma disk_unit {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (t:ℂ) ∈ disk := by
  rw [disk,mem_ofPred_eq,norm_real,Real.norm_of_nonneg ht.1]
  linarith [ht.2]

lemma plus_ne (p : ℝ) : (p:ℂ)+I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

lemma arc_norm (p : ℝ) : ‖arc p‖ = 1 := by
  rw [arc,norm_div,show (p:ℂ)-I = conj ((p:ℂ)+I) by simp [sub_eq_add_neg],
    RCLike.norm_conj,div_self (norm_ne_zero_iff.mpr (plus_ne p))]

lemma arc_conj (p : ℝ) : arc (-p) = conj (arc p) := by
  rw [arc,arc,map_div₀,map_add,map_sub,conj_I,conj_ofReal,ofReal_neg,
    show -(p:ℂ)-I = -((p:ℂ)- -I) by ring,show -(p:ℂ)+I = -((p:ℂ)+ -I) by ring,
    neg_div_neg_eq]

lemma arc_left (hp : |p| ≤ 1) : (arc p).re ≤ 0 := by
  rw [arc,Complex.div_re]
  simp only [add_re,sub_re,add_im,sub_im,ofReal_re,ofReal_im,I_re,I_im]
  rw [← add_div]
  apply div_nonpos_of_nonpos_of_nonneg _ (normSq_nonneg _)
  nlinarith [sq_abs p,abs_nonneg p]

lemma arc_zone (hp : |p| ≤ 1) : arc p ∈ zone := by
  refine ⟨by rw [arc_norm]; norm_num,?_⟩
  have hh : ‖1+arc p‖^2 ≤ 2 := by
    rw [← normSq_eq_norm_sq,normSq_add,normSq_one,normSq_eq_norm_sq,arc_norm,
      one_mul,conj_re]
    linarith [arc_left hp]
  nlinarith

def channel (w : ℂ) : Side → ℂ
  | .plus => 1
  | .minus => w

def ell (w : ℂ) := (1+w)/96
def line (w : ℂ) (i : Side) := (channel w i-channel w i.other)/288
def third (w : ℂ) (i : Side) := channel w i/24
def slope (w : ℂ) (i : Side) := line w i • e + third w i • e₃
def start (w z : ℂ) (i : Side) := e + z • slope w i

lemma channel_sum (w : ℂ) (i : Side) : channel w i + channel w i.other = 1+w := by
  cases i <;> simp [channel,Side.other,add_comm]

lemma channel_bound (hw : w ∈ zone) (i : Side) : ‖channel w i‖ ≤ 1.0001 := by
  cases i
  · norm_num [channel]
  exact hw.1.le

lemma line_neg (w : ℂ) (i : Side) : line w i.other = -line w i := by
  cases i <;> simp only [line,Side.other] <;> ring

lemma line_bound (hw : w ∈ zone) (i : Side) : ‖line w i‖ ≤ 0.00695 := by
  rw [line,norm_div,norm_ofNat]
  cases i <;> simp only [Side.other,channel] <;>
    linarith [norm_sub_le (1:ℂ) w,norm_sub_le w (1:ℂ),norm_one (α := ℂ),hw.1]

lemma third_bound (hw : w ∈ zone) (i : Side) : ‖third w i‖ ≤ 0.04168 := by
  rw [third,norm_div,norm_ofNat]
  linarith [channel_bound hw i]

lemma ell_bound (hw : w ∈ zone) : ‖ell w‖ ≤ 0.01474 := by
  rw [ell,norm_div,norm_ofNat]
  linarith [hw.2]

lemma slope_shape (w : ℂ) (i : Side) : Shape 1 (slope w i) :=
  (shape_e.scale _).add (shape_e₃.scale _)
lemma start_shape (w z : ℂ) (i : Side) : Shape 1 (start w z i) :=
  shape_e.add ((slope_shape ..).scale _)

end Arc
end DelayedHopf
