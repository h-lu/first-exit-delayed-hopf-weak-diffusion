module

public import HopfSolutions.Proof.EnclosureDrive

/-! Linear forms and residuals for the first two even frequencies, multiplied by six. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


structure Quad (R : Type) where
  f : R
  x : R
  z : R
  t : R

def Q (a : Fields) (r : ℝ) : Quad ℂ :=
  ⟨prim a .plus r 0,second (prim a .plus r),prim a .minus r 0,second (prim a .minus r)⟩

def rx {R : Type} [Ring R] (q : Quad R) := 4*q.f+4*q.x+2*q.z+2*q.t
def rz {R : Type} [Ring R] (q : Quad R) := 2*q.f+q.x+4*q.z+2*q.t
def rt {R : Type} [Ring R] (q : Quad R) := 2*q.f+2*q.x+4*q.z+4*q.t
def rg {R : Type} [Ring R] (x z t : R) := 2*x+2*z+t

def X (a : Fields) (r : ℝ) := second (a r).2.1
def Z (a : Fields) (r : ℝ) := (a r).2.2 0
def T (a : Fields) (r : ℝ) := second (a r).2.2
def UH (a : Fields) (r : ℝ) := ‖tail (a r).2.1‖
def VH (a : Fields) (r : ℝ) := ‖tail (a r).2.2‖

variable {w : ℂ} {a : Fields} {h r : ℝ} {L : Budget ℝ}

lemma Model.ne (s : Model w a) : w ≠ 0 := norm_pos_iff.mp (by rw [s.unitary]; norm_num)

lemma x_eq (s : Model w a) (hr : r ∈ Span) :
    (3+(r:ℂ))*X a r = second (EvenFlow.drive false w 1 0 a .plus r) := by
  have ht := s.plus_off hr (show Even (2:ℤ) from even_two) (by decide)
  norm_num [symbol] at ht
  rw [X,second_apply,second_apply]
  linear_combination 2*ht

lemma z_eq (s : Model w a) (hr : r ∈ Span) :
    ((r:ℂ)-w⁻¹)*Z a r = EvenFlow.drive false w 1 0 a .minus r 0 := by
  have ht := s.minus hr (show Even (0:ℤ) from Even.zero)
  norm_num [symbol] at ht
  apply mul_left_cancel₀ s.ne
  rw [Z,← ht,← mul_assoc,mul_sub,mul_inv_cancel₀ s.ne]

lemma t_eq (s : Model w a) (hr : r ∈ Span) :
    ((r:ℂ)+3*w⁻¹)*T a r = second (EvenFlow.drive false w 1 0 a .minus r) := by
  have ht := s.minus hr (show Even (2:ℤ) from even_two)
  norm_num [symbol] at ht
  apply mul_left_cancel₀ s.ne
  rw [T,second_apply,second_apply,← mul_assoc w,mul_add,mul_left_comm w 3,mul_inv_cancel₀ s.ne]
  linear_combination 2*ht

lemma center_eq (s : Model w a) (hr : r ∈ Span) :
    6*mainTerm a .minus r 0 = rz (Q a r) := by
  rw [mainTerm,Arc.add_apply,Arc.smul_apply,low_center (prim_shape s .minus hr).sym,
    low_center (prim_shape s Side.minus.other hr).sym]
  simp only [rz,Q,Side.other]
  ring

lemma x_main (a : Fields) (r : ℝ) :
    6*second (mainTerm a .plus r) =
      rx (Q a r)+2*(2*prim a .plus r 4)+(2*prim a .minus r 4) := by
  rw [mainTerm,map_add,map_smul,low_second,low_second]
  simp only [rx,Q,Side.other,smul_eq_mul]
  ring

lemma t_main (a : Fields) (r : ℝ) :
    6*second (mainTerm a .minus r) =
      rt (Q a r)+2*(2*prim a .minus r 4)+(2*prim a .plus r 4) := by
  rw [mainTerm,map_add,map_smul,low_second,low_second]
  simp only [rt,Q,Side.other,smul_eq_mul]
  ring

lemma fourth_prim {i : Side} {A B H : ℝ} (s : Model w a) (hr : r ∈ Span)
    (c : Stock (component a i) r A B H) : ‖2*prim a i r 4‖ ≤ H :=
  (fourth_le (prim_shape s i hr).sym).trans (c.prim_tail_le s hr)

lemma residual {m v x z p : ℂ} {E U V : ℝ} (hm : 6*m = p+2*x+z)
    (he : ‖v-m‖ ≤ E) (hx : ‖x‖ ≤ U) (hz : ‖z‖ ≤ V) :
    ‖6*v-p‖ ≤ 6*E + 2*U + V := by
  rw [show 6*v-p = 6*(v-m)+2*x+z by linear_combination hm]
  apply (norm_add_le ..).trans
  apply add_le_add _ hz
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_ofNat]
  gcongr

lemma x_res (s : Model w a) (hr : r ∈ Span) (hh : r ≤ h) (C : Covers a r L) :
    ‖6*((3+(r:ℂ))*X a r)-rx (Q a r)‖ ≤ 6*ex h L + 2*L.u + L.v := by
  rw [x_eq s hr]
  apply residual (x_main a r) _ (fourth_prim s hr C.plus) (fourth_prim s hr C.minus)
  rw [← map_sub]
  exact (second_le (main_mirror s .plus hr)).trans (plus_error s hr hh C)

lemma t_res (s : Model w a) (hr : r ∈ Span) (hh : r ≤ h) (C : Covers a r L) :
    ‖6*(((r:ℂ)+3*w⁻¹)*T a r)-rt (Q a r)‖ ≤ 6*et h L + 2*L.v + L.u := by
  rw [t_eq s hr]
  apply residual (t_main a r) _ (fourth_prim s hr C.minus) (fourth_prim s hr C.plus)
  rw [← map_sub]
  exact (second_le (main_mirror s .minus hr)).trans (minus_error s hr hh C).rest

lemma z_res (s : Model w a) (hr : r ∈ Span) (hh : r ≤ h) (C : Covers a r L) :
    ‖6*(((r:ℂ)-w⁻¹)*Z a r)-rz (Q a r)‖ ≤ 6*ez h L := by
  rw [z_eq s hr,← center_eq s hr,← mul_sub,norm_mul,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (minus_error s hr hh C).zero (by norm_num)

end Enclosure
end DelayedHopf
