module

public import HopfSolutions.Proof.LapCube
public import HopfSolutions.Proof.ArcOddUnique

/-! Inversion of the two odd equations with an arbitrary common translation. -/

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

def baseRate (x : ℝ) := x^(7/8:ℝ)
def Close (P : Spectrum) := ∃ D > (0:ℝ), ∀ᶠ x in 𝓝[>] (0:ℝ),
  ‖P x - Arc.e‖ ≤ D*baseRate x

structure Weak (w : ℂ) (P Q : Spectrum) : Prop where
  unit : ‖w‖ = 1
  cont : ContinuousOn P (Icc 0 1)
  second : ContinuousOn Q (Icc 0 1)
  parity : ∀ x ∈ Icc (0:ℝ) 1, Arc.Kind 1 (P x)
  zero : P 0 = Arc.e
  near : Close P
  eqn : ∀ x ∈ Ioc (0:ℝ) 1, ∀ n : ℤ, Odd n →
    P x n = w*x/(3*(w*x-symbol n)) * Arc.average3 P P Q x n

lemma transform_eqn (hp : Pair k (rawOdd P) A) (hq : Pair k (rawOdd Q) A')
    (hP : Continuous P) (hQ : Continuous Q) (hw : ‖w‖ = 1)
    (he : ∀ z : ℂ, k < z.re →
      -w * deriv (fun u => A u n) z = symbol n*A z n + w*tripleMode (A z) (A z) (A' z) n)
    (hx : x ∈ Ioc (0:ℝ) 1) (hn : Odd n) :
    P x n = w*x/(3*(w*x-symbol n)) * Arc.average3 P P Q x n := by
  have hh := hp.map (Arc.atMode n)
  have hg := (triple_pair hp hp hq hP hP hQ).map (Arc.atMode n)
  have ht := ((hh.diff.smul w).sub (hh.smul (symbol n))).unique (hg.smul w)
    (fun z hz => by
      change w * -deriv (fun u => A u n) z - symbol n * A z n =
        w * tripleMode (A z) (A z) (A' z) n
      rw [mul_neg,← neg_mul,he z hz,add_sub_cancel_left]) hx.1
  simp only [timesX,Arc.atMode_apply,rawOdd,product3,Arc.smul_apply,smul_eq_mul,
    basis_exact hx.1] at ht
  have hv := Arc.odd_denom hw hx hn
  have hu := Complex.ofReal_ne_zero.mpr (rootK_pos hx.1).ne'
  field_simp at ht ⊢
  linear_combination ht

lemma admissible_weak (hp : Admissible k B (missing A)) (hq : Admissible k C (missing A'))
    (hw : ‖w‖ = 1) (hv : ∀ z : ℂ, k < z.re → ∀ n : ℤ, Even n → A z n = 0)
    (he : ∀ z : ℂ, k < z.re → ∀ n,
      -w * deriv (fun u => A u n) z = symbol n*A z n + w*tripleMode (A z) (A z) (A' z) n) :
    Weak w (oddField k A) (oddField k A') := by
  refine ⟨hw,hp.odd_cont.continuousOn,hq.odd_cont.continuousOn,
    fun x _ n hn => hp.odd_parity (Int.even_iff.mpr (by omega))
      (fun z hz => hv z hz _ (Int.even_iff.mpr (by omega))) x,
    odd_zero ..,hp.origin_odd,fun x hx n hn => ?_⟩
  exact transform_eqn hp.odd_pair hq.odd_pair hp.odd_cont hq.odd_cont hw
    (fun z hz => he z hz n) hx hn

end Bromwich
end DelayedHopf
