module

public import HopfSolutions.Proof.LapSource

/-! Inverting the odd remainder at the strength required by the weighted uniqueness theorem. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Bromwich

open Emission

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup G] [NormedSpace ℂ G]
variable [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {a : Data} {b : Setup} {Y : Inner} {k x y t r s u v α γ δ ε B C K D M L : ℝ}
variable {z w c h : ℂ} {n : ℤ} {F : ℂ → E} {f : ℝ → E} {A : ℂ → Modes} {P Q : Spectrum}

def missing (A : ℂ → Modes) (z : ℂ) := A z - baseOdd z
def oddField (k : ℝ) (A : ℂ → Modes) (x : ℝ) :=
  Arc.e + (rootK x:ℂ) • recover k (missing A) x
def rawOdd (P : Spectrum) (x : ℝ) := basis x • P x

lemma admissible_odd (hk : 1 < k) (hb : 0 < B)
    (hd : ∀ z : ℂ, k < z.re → DifferentiableAt ℂ A z)
    (he : ∀ z : ℂ, k < z.re → ‖A z-baseOdd z‖ ≤ oddError B ‖z‖) :
    Admissible k (9*B) (missing A) := by
  have hp := zero_lt_one.trans hk
  refine ⟨hp,by positivity,?_,?_⟩
  · intro z hz
    apply (hd z hz).sub
    have hn : 0 < (6*z).re := by simpa using (hp.trans hz)
    have ht : DifferentiableAt ℂ (fun z : ℂ => (6*z)^(1/2:ℂ)) z :=
      (show DifferentiableAt ℂ (fun v : ℂ => 6*v) z by fun_prop).cpow_const
        (Complex.mem_slitPlane_iff.mpr (Or.inl hn))
    exact (ht.inv (Complex.cpow_ne_zero_iff.mpr (Or.inl (right_ne hn)))).smul
      (differentiableAt_const _)
  intro z hz
  have hu := (hk.trans hz).le.trans (Complex.re_le_norm z)
  have hr := zero_lt_one.trans_le hu
  have hl := Real.log_le_rpow_div hr.le (by norm_num : (0:ℝ)<1/8)
  have hh := Real.one_le_rpow hu (by norm_num : (0:ℝ) ≤ 1/8)
  apply (he _ hz).trans
  rw [oddError,show (3/2:ℝ) = 11/8+1/8 by norm_num,Real.rpow_add hr]
  field_simp
  linarith

lemma odd_zero (k : ℝ) (A : ℂ → Modes) : oddField k A 0 = Arc.e := by
  simp [oddField,rootK]

lemma Admissible.odd_cont (h : Admissible k B (missing A)) :
    Continuous (oddField k A) := by
  have hc := h.recover_cont
  unfold oddField rootK
  fun_prop

lemma Admissible.odd_pair (h : Admissible k B (missing A)) :
    Pair k (rawOdd (oddField k A)) A := by
  have he : rawOdd (oddField k A) =
      fun x => basis x • Arc.e + recover k (missing A) x := by
    funext x
    rw [rawOdd,oddField,smul_add,smul_smul]
    rcases lt_or_ge 0 x with hx | hx
    · have hn := Complex.ofReal_ne_zero.mpr (rootK_pos hx).ne'
      rw [basis_exact hx,inv_mul_cancel₀ hn,one_smul]
    rw [h.support hx,smul_zero]
  rw [he]
  apply ((basis_pair h.edge.le).add h.pair).congr
  exact fun z _ => add_sub_cancel ..

end Bromwich
end DelayedHopf
