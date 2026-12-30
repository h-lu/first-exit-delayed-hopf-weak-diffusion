module

public import HopfSolutions.Proof.FinishGauge

/-! Uniform small ratios for the two parity budgets and the original normalization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Completion

open Passage Tracks Spectral Carrier Scaled Modal Segment ZeroMode
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}
variable {D Y w₀ R₀ M₀ : ℝ} {n : ℤ} {q : Bool} {u₀ : Trajectory} {J₀ : DiskFlow.Pair}

def tiny (η r D : ℝ) := D*Real.sqrt (η/r) ≤ 1/64

def threshold (D : ℝ) := 2/(1/(64*D))^2

lemma tiny_of (hs : Shape a b η B F) (ht : t ∈ triangle a F.left F.right)
    (hd : 0 < D) (hk : threshold D ≤ b.Kstar) : tiny η (F.dist a t) D := by
  have hh := Atlas.small_ratio hs ht (by positivity : 0 < 1/(64*D)) hk
  exact (mul_le_mul_of_nonneg_left hh hd.le).trans_eq (by field_simp)

namespace tiny
variable (h : tiny η r D)
include h

lemma mono (hm : M ≤ D) : tiny η r M :=
  (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _)).trans h

lemma power (hr : Range η r) (hd : 0 ≤ D) : D*Scalar.power (η/r) ≤ 1/64 := by
  apply le_trans _ h
  rw [Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (div_pos hr.ep hr.rp) ((div_le_one hr.rp).mpr hr.small)
      (by norm_num : (1:ℝ)/2 ≤ 2/3)) hd

lemma ratio (hr : Range η r) (hd : 0 ≤ D) : D*(η/r) ≤ 1/64 :=
  (mul_le_mul_of_nonneg_left (Scalar.power_ge hr) hd).trans (h.power hr hd)

lemma plain (hr : Range η r) (hd : 0 ≤ D) : D*η ≤ 1/64 :=
  (mul_le_mul_of_nonneg_left (le_div_self hr.ep.le hr.rp hr.cap) hd).trans (h.ratio hr hd)

end tiny

lemma original (hb : Budget η r m w K J) (hs : Short m J) :
    JetBound m w (2*(Real.sqrt η*(K*amp r)+η^2*K)) J := by
  have hh := ((hb.odd.smul (Real.sqrt η:ℂ)).add (hb.even.smul ((η:ℂ)^2)) hb.radius.le)
  rw [← recompose hb.range.ep,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_pow,Complex.norm_real,Real.norm_of_nonneg hb.range.ep.le] at hh
  exact hh.frozen hb.radius.le hs

lemma unclipped (hb : Budget η r m w K J) (hs : Short m J) (ht : tiny η r K) :
    JetBound m w 1 J := by
  have hr := hb.range
  apply jet_le (original hb hs)
  have hh : Real.sqrt η*(K*amp r) ≤ 1/64 := by
    unfold tiny at ht
    rw [Real.sqrt_div hr.ep.le] at ht
    simpa only [amp,div_eq_mul_inv,mul_left_comm,mul_assoc,mul_comm] using ht
  have hv := (mul_le_mul_of_nonneg_left (pow_le_of_le_one hr.ep.le hr.eta
    (show (2:ℕ) ≠ 0 by decide)) hb.Kpos.le).trans (ht.plain hr hb.Kpos.le)
  linarith only [hh,hv]

def physicalCost (ρ K : ℝ) := 2*K*(amp ρ+1)

lemma physical (hb : Budget η r m w K J) (hs : Short m J) (hρ : 0 < ρ)
    (hr : ρ ≤ r) (hm : physicalCost ρ K ≤ M) : JetBound m w (M*Real.sqrt η) J := by
  apply jet_le (original hb hs)
  apply le_trans _ (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _))
  have he := hb.range.ep
  have hv := hb.range.eta
  have hh : η^2 ≤ Real.sqrt η := by
    rw [Real.le_sqrt (sq_nonneg _) he.le]
    rw [← pow_mul]
    exact pow_le_of_le_one he.le hv (by decide)
  have hk := hb.Kpos
  unfold physicalCost
  linarith only [mul_le_mul_of_nonneg_right hh hk.le,
    mul_le_mul_of_nonneg_left (amp_anti hρ hr) (mul_nonneg hk.le (Real.sqrt_nonneg η))]

end Completion
end DelayedHopf
