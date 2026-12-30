module

public import HopfSolutions.Proof.RayIdentify
public import HopfSolutions.Proof.BeamWeight

/-! The incident packet and its reflected product under complex spatial translations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DiskFlow


open Carrier
open Complex (I)

variable {a : Data} {η : ℝ}

def seed (a : Data) (η : ℝ) (i : Side) (m : ℤ) :=
  incidentCoeff a η (s₀ a η) (i.sign * N a η + m)

def move (m : ℤ) (z : ℂ) := Complex.exp (m*z*I)

def feed (a : Data) (η : ℝ) (X : Space) (z : ℂ) : State := fun i =>
  ∑ m ∈ offsets a η, seed a η i m * fourier m X * move m z

def datum (a : Data) (η : ℝ) (X : Space) (z : ℂ) : State := fun i =>
  feed a η X z i * conj (feed a η X (conj z) i)

lemma feed_real (a : Data) (η : ℝ) (X : Space) (x : ℝ) :
    feed a η X x = initial a η (X + (x:Space)) := by
  ext1 i
  simp only [feed,initial,Cwave,incident,slow,mul_zero,add_zero,seed,Band.wave_add,
    Band.wave_real,Complex.ofReal_mul,Complex.ofReal_intCast,move,mul_assoc]

lemma feed_zero (a : Data) (η : ℝ) (X : Space) :
    feed a η X 0 = initial a η X := by
  simpa using feed_real a η X 0

lemma datum_real (a : Data) (η : ℝ) (X : Space) (x : ℝ) :
    datum a η X x = squares (initial a η (X + (x:Space))) := by
  ext1 i
  simp only [datum,Complex.conj_ofReal,feed_real,squares,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_pow]

lemma datum_zero (a : Data) (η : ℝ) (X : Space) :
    datum a η X 0 = squares (initial a η X) := by
  simpa using datum_real a η X 0

lemma cont_feed (a : Data) (η : ℝ) : Continuous fun p : Space × ℂ => feed a η p.1 p.2 := by
  apply continuous_pi
  intro i
  unfold feed move
  fun_prop

lemma cont_datum (a : Data) (η : ℝ) : Continuous fun p : Space × ℂ => datum a η p.1 p.2 := by
  apply continuous_pi
  intro i
  unfold datum feed move
  fun_prop

lemma analytic_feed (a : Data) (η : ℝ) (X : Space) (i) :
    Differentiable ℂ fun z => feed a η X z i := by
  unfold feed move
  fun_prop

lemma analytic_datum (a : Data) (η : ℝ) (X : Space) (i) :
    Differentiable ℂ fun z => datum a η X z i := by
  have h := analytic_feed a η X i
  refine h.mul (fun z => ?_)
  simpa only [starRingEnd_apply,star_star] using! (h (conj z)).conj_conj

lemma feed_translate (a : Data) (η : ℝ) (X : Space) (x : ℝ) (z : ℂ) :
    feed a η X (x+z) = feed a η (X+(x:Space)) z := by
  ext1 i
  apply Finset.sum_congr rfl
  intro m _
  rw [Band.wave_add,Band.wave_real,Complex.ofReal_mul,Complex.ofReal_intCast,move,move,
    mul_add,add_mul,Complex.exp_add]
  ring

end DiskFlow
end DelayedHopf
