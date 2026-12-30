module

public import HopfSolutions.Proof.EvenIntAlgebra

/-! The coupled Volterra equations in primitive form via uniqueness of the Laplace transform. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenIntegral

open Emission Bromwich EvenFlow

variable {a : Data} {b : Setup} {Y : Inner} {K x t v r B C L : ℝ} {z c w h k : ℂ} {n : ℤ}
variable {P Q R S D E U V : Spectrum} {A G H J : ℂ → Modes}

structure Match (K : ℝ) (P : Spectrum) (A : ℂ → Modes) : Prop where
  transform : Pair K P A
  cont : ContinuousOn P (Ici 0)

lemma match_integral (ha : Admissible K B (divided A h)) :
    Match K (integralField K A h) (divided A h) :=
  ⟨ha.pair,ha.recover_cont.continuousOn⟩

lemma match_double (ha : Admissible K B (missing A)) (hg : Admissible K C (missing G)) :
    Match K (product2 (oddField K A) (oddField K G)) (fun z => Arc.mul (A z) (G z)) :=
  ⟨double_pair ha.odd_pair hg.odd_pair ha.odd_cont hg.odd_cont,
    product2_cont ha.odd_cont hg.odd_cont⟩

lemma Match.scale (hp : Match K P A) (c : ℂ) :
    Match K (fun x => c • P x) (fun z => c • A z) :=
  ⟨hp.transform.smul c,(continuousOn_const (c := c)).smul hp.cont⟩

lemma source_pair (hk : 0 ≤ K) (hd : Match K D A) (he : Match K E G)
    (hu : Match K U H) (hv : Match K V J) (h k : ℂ) :
    Pair K (source h k D E U V) (force h k A G H J) :=
  ((((hu.transform.prim hk hu.cont).add ((hd.transform.prim hk hd.cont).smul h)).add
    ((he.transform.prim hk he.cont).smul k)).add
      (hd.transform.vol hu.transform hd.cont hu.cont)).add
        (he.transform.vol hv.transform he.cont hv.cont)

def Equation (w h k : ℂ) (D E U V : Spectrum) :=
  ∀ x ∈ Interior, ∀ n : ℤ, Even n →
    (w*x-symbol n)*U x n = w*source h k D E U V x n

structure System (w h k : ℂ) (D P Q U V : Spectrum) : Prop where
  u : ContinuousOn U Below
  v : ContinuousOn V Below
  parity : ∀ x ∈ Below, ∀ n : ℤ, Odd n → U x n = 0 ∧ V x n = 0
  plus : Equation 1 h k D P U V
  minus : Equation w k h D Q V U

lemma equation (hk : 0 ≤ K) (hd : Match K D A) (he : Match K E G)
    (hu : Match K U (divided H h)) (hv : Match K V (divided J k))
    (hc : ∀ z : ℂ, K < z.re → DifferentiableAt ℂ H z)
    (hs : ∀ z : ℂ, K < z.re → ∀ n,
      -w * deriv (fun s => H s n) z =
        symbol n*H z n + w*(Arc.mul (A z) (H z) n + Arc.mul (G z) (J z) n) -
          h*(if n = 0 then 1 else 0)) : Equation w h k D E U V := by
  intro x hx n _
  have hp := hu.transform.map (Arc.atMode n)
  have hq := (source_pair hk hd he hu hv h k).map (Arc.atMode n)
  have ht := ((hp.diff.smul w).sub (hp.smul (symbol n))).unique (hq.smul w)
    (fun z hz => force_eq (hc z hz) (right_ne (hk.trans_lt hz)) (hs z hz n) k) hx.1
  simp only [timesX,Arc.atMode_apply,smul_eq_mul] at ht
  rw [sub_mul,mul_assoc]
  exact ht

end EvenIntegral
end DelayedHopf
