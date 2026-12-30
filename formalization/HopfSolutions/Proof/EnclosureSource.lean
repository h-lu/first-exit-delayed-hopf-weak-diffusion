module

public import HopfSolutions.Proof.EnclosureLog

/-! The regularized zero equation has exactly the three boundary terms in the linear form. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


def eg (h : ℝ) (L : Budget ℝ) :=
  0.028*(1+L.a+L.c/2)+0.056*(L.b+L.u+(L.d+L.v)/2)+0.049*h

variable {w : ℂ} {a : Fields} {r h : ℝ} {L : Budget ℝ}

lemma dg_bound (s : Model w a) (hr : r ∈ Span) (hh : r ≤ h) (P : Past w a r) (C : Covers a r L) :
    ‖EvenFlow.drive true w 1 0 a .plus r 0‖ ≤ eg h L := by
  have hu := deriv_history s.zone s.unitary .plus .minus (s.trace .plus) hr C.plus
    (0.687*(7/4)) (0.378*(9/16))
    (fun v hv => log_plus s hr hv (P v (Ioo_subset_Ico_self hv)))
  have hv := deriv_history s.zone s.unitary .plus .plus (s.trace .minus) hr C.minus
    0 (0.687/2 + 0.378*(9/16))
    (fun v hv => log_minus s hr hv (P v (Ioo_subset_Ico_self hv)))
  simp only [EvenFlow.drive,source,charge,Side.other,kernelAt,ite_true,one_smul,zero_div,
    zero_smul,add_zero,Arc.add_apply,Arc.smul_apply]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_div,norm_one,Complex.norm_ofNat]
  apply (add_le_add (norm_add_le ..) (mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 1/2 by norm_num))).trans
  unfold eg
  linarith only [(kd_bound s.zone .plus .minus hr).zero,hu,hh,hr.1]

lemma g_eq (s : Model w a) (hr : r ∈ Span) :
    6*G w 1 0 a r-rg (X a r) (Z a r) (T a r) =
      6*EvenFlow.drive true w 1 0 a .plus r 0 := by
  obtain ⟨hu,h0,hv⟩ := s.shapes r hr
  rw [G,Arc.add_apply,map_add,map_smul,Arc.add_apply,Arc.smul_apply,low_center hu.sym,
    low_center hv.sym,h0]
  unfold rg X Z T
  ring

lemma g_res (s : Model w a) (hr : r ∈ Span) (hh : r ≤ h) (P : Past w a r) (C : Covers a r L) :
    ‖6*G w 1 0 a r-rg (X a r) (Z a r) (T a r)‖ ≤ 6*eg h L := by
  rw [g_eq s hr,norm_mul,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (dg_bound s hr hh P C) (by norm_num)

end Enclosure
end DelayedHopf
