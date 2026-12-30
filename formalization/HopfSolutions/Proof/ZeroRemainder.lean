module

public import HopfSolutions.Proof.ZeroCorrected

/-! The nonresonant remainder uses both parity estimates at their actual spatial radius. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ZeroMode

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

def remainderCost (L M : ℝ) := L*(24*L^2*M + 49*L^3)

lemma remainder_size (hb : Budget η r m w L J) (hc : ‖beta χ‖ ≤ L)
    (hp : Each m w P (L*amp r)) (hd : Mass m w (part true η J-duo 1 P) (M*improved η r))
    (ht : Mass m w (Scaled.tail false η J) (L*η*amp r^2)) :
    Mass m w (remainder0 η χ P J) (remainderCost L M*η*amp r^4) := by
  have hw := hb.radius
  have he := hb.range.ep
  have hl := hb.Kpos
  have hv := hb.range.ap
  have hg := hp.one hw.le
  have hh := tangent_change (hb.odd.mono (show L*amp r ≤ 4*(L*amp r) by
    linarith only [mul_pos hl hv])) hg hd hb.even hw
  have hs := spike_mass hw.le (Budget.zero hb)
  have hdiff : part false η J - Scaled.spike 0 (bottom η J) = Scaled.tail false η J := by
    rw [part_false,add_sub_cancel_left]
  rw [← hdiff] at ht
  have h₂ := hg.tangent ht hw
  rw [tangent_sub hb.even.lines hg.lines hs.lines] at h₂
  have h₃ := (hb.even.cubic hw).smul ((η:ℂ)^3)
  have h₄ := (((hh.add h₂ hw.le).add h₃ hw.le).by_beta hc)
  have hf : remainder0 η χ P J = betaLoad χ
      (tangent (part true η J) (part false η J) - tangent (duo 1 P) (part false η J) +
        (tangent (duo 1 P) (part false η J) - tangent (duo 1 P) (Scaled.spike 0 (bottom η J))) +
        (η:ℂ)^3 • cubic (part false η J)) := by
    unfold remainder0
    congr 1
    simp only [reaction,Bool.false_eq_true,ite_false]
    abel
  rw [hf]
  apply h₄.mono
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg he.le]
  have hz : η^3 ≤ η*amp r^4 := by
    rw [pow_succ',mul_le_mul_iff_right₀ he]
    exact (pow_le_one₀ he.le hb.range.eta).trans (one_le_pow₀ hb.range.a1)
  unfold improved remainderCost
  linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ L^4 by positivity)]

def oddFee (a : Data) (b : Setup) (ρ C K L H : ℝ) := 4*oddCost a b ρ C K H + L

namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (q : Prepared h)
include q

lemma remainder (ht : t ∈ h.region) (hp : Atlas.Region a F ρ t p) (i : Channel) :
    pnorm (bigDegree b η) (F.rad b η t.re) (remainder0 η χ (h.P p t) (h.U t) i 0) ≤
      remainderCost L (oddFee a b ρ C K L H)*η*amp (F.dist a t)^4 :=
  (remainder_size (h.stage ht hp).toBudget h.beta_bound (h.stage ht hp).base
    (h.odd q.odd ht hp) (h.tail ht false)).single (h.wpos ht.1).le i 0

end Prepared

end ZeroMode
end DelayedHopf
