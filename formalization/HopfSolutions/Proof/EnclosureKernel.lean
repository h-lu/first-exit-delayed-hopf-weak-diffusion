module

public import HopfSolutions.Proof.EnclosureModes

/-! Perturbing a convolution kernel while preserving the factor one half at frequency zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


structure PairBound (u : Modes) (c d : ℝ) : Prop where
  zero : ‖u 0‖ ≤ c
  rest : ‖off u‖ ≤ d

variable {u v : Modes} {c d c' d' x h v' : ℝ} {w : ℂ}

lemma PairBound.mono (hu : PairBound u c d) (hc : c ≤ c') (hd : d ≤ d') :
    PairBound u c' d' := ⟨hu.zero.trans hc,hu.rest.trans hd⟩

lemma PairBound.add (hu : PairBound u c d) (hv : PairBound v c' d') :
    PairBound (u+v) (c+c') (d+d') := by
  constructor
  · rw [Arc.add_apply]
    exact (norm_add_le ..).trans (add_le_add hu.zero hv.zero)
  rw [map_add]
  exact (norm_add_le ..).trans (add_le_add hu.rest hv.rest)

lemma PairBound.scale (hu : PairBound u c d) (z : ℂ) {B : ℝ} (hz : ‖z‖ ≤ B) :
    PairBound (z • u) (B*c) (B*d) := by
  constructor
  · rw [Arc.smul_apply,norm_mul]
    exact mul_le_mul hz hu.zero (norm_nonneg _) ((norm_nonneg _).trans hz)
  rw [map_smul,norm_smul]
  exact mul_le_mul hz hu.rest (norm_nonneg _) ((norm_nonneg _).trans hz)

lemma PairBound.half (hu : PairBound u c d) :
    PairBound ((1/2:ℂ) • u) (c/2) (d/2) := by
  apply (hu.scale _ (show ‖(1/2:ℂ)‖ ≤ 1/2 by norm_num)).mono <;> linarith

lemma zero_conv (hu : PairBound u c d) (hv : Mirror v) :
    ‖mul u v 0‖ ≤ c*‖v 0‖ + d/2*‖off v‖ := by
  have ht : mul u v 0 = u 0*v 0 + mul (off v) (off u) 0 := by
    conv_lhs => rw [← center_off v,center_eq]
    rw [map_add,map_smul,mul_comm' _ (atom 0),mul_zero_atom,Arc.add_apply,Arc.smul_apply,
      mul_comm (v 0),mul_comm' u]
    congr 1
    conv_lhs => rw [← center_off u,center_eq]
    rw [map_add,map_smul,mul_comm' _ (atom 0),mul_zero_atom,Arc.add_apply,Arc.smul_apply,off_apply]
    simp
  rw [ht]
  apply (norm_add_le ..).trans
  rw [norm_mul]
  apply add_le_add (mul_le_mul_of_nonneg_right hu.zero (norm_nonneg _))
  apply (mul_coord_le (off u) hv.off_coord 0).trans
  rw [show d/2*‖off v‖=‖off v‖/2*d by ring]
  exact mul_le_mul_of_nonneg_left hu.rest (by positivity)

lemma off_conv (hu : PairBound u c d) (v : Modes) :
    ‖off (mul u v)‖ ≤ d*‖v 0‖ + (c+d)*‖off v‖ := by
  have ht : off (mul u v) = v 0 • off u + off (mul u (off v)) := by
    conv_lhs => rw [← center_off v,center_eq]
    rw [map_add,map_smul,mul_comm' _ (atom 0),mul_zero_atom,map_add,map_smul]
  rw [ht]
  apply (norm_add_le ..).trans
  rw [norm_smul,mul_comm ‖v 0‖]
  apply add_le_add (mul_le_mul_of_nonneg_right hu.rest (norm_nonneg _))
  apply ((off_norm _).trans (mul_norm ..)).trans
  rw [norm_split u]
  exact mul_le_mul_of_nonneg_right (add_le_add hu.zero hu.rest) (norm_nonneg _)

lemma k0_bound : PairBound kernel0 (2/3) (2/3) := by
  constructor <;> norm_num [kernel0_center,kernel0_off_norm]

lemma k_bound (hw : w ∈ zone) (i j : Side) (hx : x ∈ Span) (hh : x ≤ h) :
    PairBound (K w i j x - kernel0) (0.020*h) (0.089*h) := by
  apply (PairBound.mk (kernel_center hw i j (disk_unit hx)) (kernel_off hw i j (disk_unit hx))).mono
    <;> rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1] <;> gcongr

lemma full_k (hw : w ∈ zone) (i j : Side) (hx : x ∈ Span) :
    PairBound (K w i j x) 0.687 0.756 := by
  have ht := (k_bound hw i j hx hx.2).add k0_bound
  rw [sub_add_cancel] at ht
  exact ht.mono (by norm_num) (by norm_num)

lemma kd_bound (hw : w ∈ zone) (i j : Side) (hx : x ∈ Span) :
    PairBound (Kd w i j x) 0.028 0.112 :=
  ⟨kernelD_center hw i j (disk_unit hx),kernelD_off hw i j (disk_unit hx)⟩

lemma link_bound (hw : w ∈ zone) (hw' : ‖w‖ = 1) (i j : Side) (hx : x ∈ Span)
    (hv : v' ∈ Icc (0:ℝ) x) (hh : x ≤ h) :
    PairBound (link false w i j x v' - kernel0) (0.028*h) (0.097*h) := by
  have he := (k_bound hw i j (EvenFlow.sub_mem hx hv) ((sub_le_self _ hv.1).trans hh)).scale _
    (J_unit hw' hx hv)
  have hf := he.add (k0_bound.scale _ (J_drift hw hx hv))
  rw [smul_sub,sub_smul,one_smul,sub_add_sub_cancel] at hf
  have hh' := hx.1
  exact hf.mono (by linarith) (by linarith)

end Enclosure
end DelayedHopf
