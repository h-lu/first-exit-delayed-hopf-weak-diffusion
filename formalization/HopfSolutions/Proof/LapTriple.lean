module

public import HopfSolutions.Proof.LapDouble

/-! The unnormalized triple Volterra density from iterated positive convolution. -/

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
variable {z w c : ℂ} {n : ℤ} {F : ℂ → E} {f : ℝ → E} {A : ℂ → Modes} {P Q : Spectrum}

variable {R : Spectrum}

def product3 (P Q R : Spectrum) (x : ℝ) :=
  ((x:ℂ)/(3*rootK x)) • Arc.average3 P Q R x

lemma product3_cont (hp : Continuous P) (hq : Continuous Q) (hr : Continuous R) :
    ContinuousOn (product3 P Q R) (Ioi 0) := by
  unfold product3
  have hn : ∀ x ∈ Ioi (0:ℝ), (3:ℂ)*rootK x ≠ 0 := fun _ hx =>
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (rootK_pos hx).ne')
  exact (Complex.continuous_ofReal.continuousOn.div
    (by unfold rootK; fun_prop : ContinuousOn (fun t => (3:ℂ)*rootK t) (Ioi 0)) hn).smul
      (average3_cont hp hq hr).continuousOn

lemma triple_entry (P Q R : Spectrum) (hx : 0 < x) (ht : t ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc 0 (1-t)) :
    (x:ℂ) • Arc.mul (rawOdd P (t*x))
      ((x:ℂ) • Arc.mul (rawOdd Q (u*x)) (rawOdd R ((1-t)*x-u*x))) =
      ((x:ℂ)/(3*rootK x)) • Arc.density (t,u) • Arc.tri P Q R x (t,u) := by
  have hr : 0 ≤ (1-t-u)*x := mul_nonneg (sub_nonneg.mpr hu.2) hx.le
  rw [← sub_mul,rawOdd,rawOdd,rawOdd,positive_basis (mul_nonneg ht.1 hx.le),
    positive_basis (mul_nonneg hu.1 hx.le),positive_basis hr]
  simp only [map_smul,smul_apply,smul_smul]
  have he := congrArg Complex.ofReal (triple_factor hx ht hu)
  push_cast at he
  rw [Arc.tri,Arc.mul_assoc',show Arc.density (t,u) •
    Arc.mul (P (t*x)) (Arc.mul (Q (u*x)) (R (Arc.part (t,u)*x))) =
    (Arc.density (t,u):ℂ) • Arc.mul (P (t*x)) (Arc.mul (Q (u*x)) (R (Arc.part (t,u)*x))) by
      rw [Complex.coe_smul]; rfl,smul_smul,← he]
  congr 1
  ring


end Bromwich
end DelayedHopf
