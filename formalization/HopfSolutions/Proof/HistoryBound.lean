module

public import HopfSolutions.Proof.EvenPrimitive

/-! The plain histories have a small norm in the exponential weight. Differentiated histories remain bounded. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {x D : ℝ} {w : ℂ} {U V : Spectrum}

def Sized (D : ℝ) (U : Spectrum) :=
  ∀ v ∈ Below, ‖U v‖ ≤ D*W v*fWeight v

lemma Sized.input (h : Sized D U) (hD : 0 ≤ D) (hc : ContinuousOn U Below) : Input U := by
  refine ⟨hc,D*W 1,mul_nonneg hD (W_pos _).le,fun v hv => ?_⟩
  exact (h v hv).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (W_mon hv.2.le le_rfl) hD) (fWeight_nn hv.2.le))

lemma Sized.plain (h : Sized D U) (hD : 0 ≤ D) (hw : w ∈ zone) (i j : Side) (hx : x ∈ Span) :
    ‖history false w i j U x‖ ≤ 0.002*D*W x := by
  rw [show (0.002:ℝ)*D = 0.001*(2*D) by ring]
  apply integral_gain hx (by positivity)
  intro v hv
  have hv' : v ∈ Below := ⟨hv.1.le,hv.2.trans_le hx.2⟩
  have hv'' : v ∈ Span := Ico_subset_Icc_self hv'
  have hh := (h v hv').trans (mul_le_mul_of_nonneg_left (fWeight_gWeight hv'')
    (mul_nonneg hD (W_pos _).le))
  exact (mul_norm ..).trans ((mul_le_mul (modK_value hw i j (v/x) hx (Ioo_subset_Icc_self hv))
    hh (norm_nonneg _) (by norm_num)).trans_eq (by unfold kernelWeight; ring))

lemma Sized.deriv (h : Sized D U) (hD : 0 ≤ D) (hw : w ∈ zone) (i j : Side) (hx : x ∈ Span) :
    ‖history true w i j U x‖ ≤ 8*D*W x := by
  rw [mul_assoc]
  apply history_bound true hw i j hx (mul_nonneg hD (W_pos _).le)
  intro v hv
  have hv' : v ∈ Below := ⟨hv.1.le,hv.2.trans_le hx.2⟩
  exact (h v hv').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (W_mon hv.2.le hx.2) hD) (fWeight_nn hv'.2.le))

lemma history_sub (d : Bool) (hw : w ∈ zone) (i j : Side)
    (hu : Input U) (hv : Input V) (hx : x ∈ Span) :
    history d w i j U x - history d w i j V x = history d w i j (U-V) x := by
  rw [history,history,← intervalIntegral.integral_sub
    (feed_int d hw i j hu hx) (feed_int d hw i j hv hx)]
  simp only [history,feed,Pi.sub_apply,map_sub]

lemma history_zero (d : Bool) (w : ℂ) (i j : Side) (U : Spectrum) :
    history d w i j U 0 = 0 := by simp [history]

lemma history_shape (hw : w ∈ zone) (i j : Side) (h : Input U) (hx : x ∈ Span)
    (hs : ∀ v ∈ Below, Shape 0 (U v)) : Shape 0 (history false w i j U x) := by
  rw [history,integral_open hx.1]
  apply shape_int ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mp
    (feed_int false hw i j h hx))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  have ht := kernel_shape hw i j (disk_unit (sub_mem hx (Ioo_subset_Icc_self hv)))
  exact (ht.scale (J w x v)).conv (hs v ⟨hv.1.le,hv.2.trans_le hx.2⟩)

end EvenFlow
end DelayedHopf
