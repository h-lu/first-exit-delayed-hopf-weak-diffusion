module

public import HopfSolutions.Proof.LapRadicals

/-! An odd pair has exactly the arcsine average divided by six as its inverse. -/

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

variable {A' : ℂ → Modes}

def product2 (P Q : Spectrum) : Spectrum :=
  (Ici (0:ℝ)).indicator fun x => (1/6:ℂ) • Arc.average2 P Q x

lemma product2_at (P Q : Spectrum) (hx : 0 ≤ x) :
    product2 P Q x = (1/6:ℂ) • Arc.average2 P Q x := indicator_of_mem hx _

lemma product2_cont (hp : Continuous P) (hq : Continuous Q) :
    ContinuousOn (product2 P Q) (Ici 0) :=
  ((continuousOn_const (c := (1/6:ℂ))).smul (average2_cont hp hq).continuousOn).congr
    (fun _ hx => product2_at _ _ hx)

lemma double_entry (P Q : Spectrum) (hx : 0 < x) (ht : t ∈ Icc (0:ℝ) 1) :
    (x:ℂ) • Arc.mul (rawOdd P (t*x)) (rawOdd Q (x-t*x)) =
      (1/6:ℂ) • (Arc.edge 1 t • Arc.pair P Q x t) := by
  have hr : 0 ≤ (1-t)*x := mul_nonneg (sub_nonneg.mpr ht.2) hx.le
  rw [show x-t*x = (1-t)*x by ring,rawOdd,rawOdd,positive_basis (mul_nonneg ht.1 hx.le),
    positive_basis hr,map_smul Arc.mul,smul_apply,map_smul,smul_smul,smul_smul]
  have he := congrArg Complex.ofReal (double_factor hx ht)
  push_cast at he
  rw [mul_assoc,he,mul_smul,Complex.coe_smul]
  rfl

lemma double_integral (P Q : Spectrum) (hx : 0 < x) :
    (∫ u in (0:ℝ)..x, Arc.mul (rawOdd P u) (rawOdd Q (x-u))) = product2 P Q x := by
  erw [rescale_unit hx,product2_at _ _ hx.le,Arc.average2,Arc.arcsine,
    ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun _ ht => double_entry _ _ hx ht

lemma double_pair (hp : Pair k (rawOdd P) A) (hq : Pair k (rawOdd Q) A')
    (hP : Continuous P) (hQ : Continuous Q) :
    Pair k (product2 P Q) (fun z => Arc.mul (A z) (A' z)) := by
  refine hp.product hq Arc.mul (fun _ hx => indicator_of_notMem (not_le.mpr hx) _)
    ((product2_cont hP hQ).mono Ioi_subset_Ici_self) (fun x hx => ?_)
  rw [hp.conv_interval hq _ hx.le]
  exact double_integral P Q hx

end Bromwich
end DelayedHopf
