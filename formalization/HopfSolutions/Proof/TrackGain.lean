module

public import HopfSolutions.Proof.TrackRegular

/-! Angular smoothing on any unaltered region. The sweep rate and degree are fixed here. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Tracks

open Passage Cells

variable {a : Data} {x y s r k c L M C D : ℝ} {v q z : ℂ} {f g : ℂ → ℂ}
variable {i : Channel} {n : ℤ} {d m : ℕ} {u w : Jet} {U V : ℂ → Jet} {S : Set ℂ}
variable {P : Problem}
variable {η χ A E : ℝ} {X : Space} {F : Trace}
variable {b : Coeff} {K : ℝ}
variable {G H : ℂ → Jet} {t : ℝ}
variable {R W R' : ℂ → Jet} {δ J : ℝ}

def Gain (k : ℕ) (u : Jet) (M : ℝ) := ∀ i n d, freq n ^ k * ‖u i n d‖ ≤ M*sqTail n

lemma gain_zero : Gain 0 u M ↔ Bound u M := by simp [Gain,Bound]

lemma Gain.lower {k l : ℕ} (hu : Gain k u M) (hl : l ≤ k) : Gain l u M := by
  intro i n d
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (freq_one n) hl)
    (norm_nonneg _)).trans (hu i n d)

lemma Gain.bound {k : ℕ} (hu : Gain k u M) : Bound u M :=
  gain_zero.mp (hu.lower (Nat.zero_le _))

lemma scaled_out (hv : Slope a v) (hs : Back a x y S) (hz : z ∈ S) (hc : 0 < c)
    (hq : c*freq n^2 ≤ q.re) (hD : 0 ≤ D) (hL : 0 < L)
    (hg : L*‖g (along z v x)‖ ≤ A*sqTail n) (hf : ∀ z ∈ S, L*‖f z‖ ≤ D) :
    L*‖out x v q g f z‖ ≤ (A+D/c)*sqTail n := by
  have ht := sqTail_pos n
  have hq' := (mul_pos hc (sq_pos_of_pos (freq_pos n))).le.trans hq
  rw [out,add_mul]
  apply (mul_le_mul_of_nonneg_left (norm_add_le ..) hL.le).trans
  rw [mul_add,norm_mul,mul_left_comm L]
  apply add_le_add
  · exact (mul_le_of_le_one_left (by positivity) (kernel_bound hq' (hs.sub hz).1)).trans hg
  rw [mul_comm L,← le_div_iff₀ hL]
  apply drive_fixed hv (hs.sub hz) (by positivity)
  intro r hr
  have hm := hf _ (hs.stays hz hv hr)
  rw [mul_comm L,← le_div_iff₀ hL] at hm
  apply hm.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hq (show 0 ≤ D/c*sqTail n/L by positivity))
  exact le_of_eq (by
    rw [show D/c*sqTail n/L*(c*freq n^2) = D/c*c/L*(freq n^2*sqTail n) by ring,
      div_mul_cancel₀ _ hc.ne',freq_tail,mul_one])

def tariff (K D : ℝ) (m : ℕ) := K*(3*D + fee m*D^3 + 1)

lemma tariff_nn (hk : 0 < K) (hD : 0 ≤ D) (m : ℕ) : 0 ≤ tariff K D m := by
  have := fee_pos m
  unfold tariff; positivity

lemma Size.angular {k : ℕ} (h : Size a x y b c K) (hz : z ∈ triangle a x y)
    (hu : Gain k u M) (hk : k ≤ 1) (i n d) :
    freq n ^ (k+1) * ‖b.load z u i n d‖ ≤ tariff K M b.m := by
  have ht := sqTail_pos n
  have hw := freq_pos n
  have hp := h.pos
  have hm := hu.bound.nn
  have hs := fee_pos b.m
  have hl : freq n^(k+1)*sqTail n ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (freq_one n) (show k+1 ≤ 2 by omega))
      ht.le).trans_eq (freq_tail _)
  by_cases hd : d ≤ b.m
  · have hb (j : ℕ) (p : ℂ) (hr : ‖p‖ ≤ K*freq n) :
        freq n^(k+1)*‖p*u i n j‖ ≤ K*M := by
      rw [norm_mul,pow_succ]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
        (by positivity)).trans
      calc
        _ = K*freq n^2*(freq n^k*‖u i n j‖) := by ring
        _ ≤ K*freq n^2*(M*sqTail n) := mul_le_mul_of_nonneg_left (hu i n j) (by positivity)
        _ = K*M*(freq n^2*sqTail n) := by ring
        _ = K*M := by rw [freq_tail,mul_one]
    have hc : freq n^(k+1)*‖b.cub i n*cubic u i n d‖ ≤ K*(fee b.m*M^3) := by
      rw [norm_mul,cubic_eq]
      have hh := triple_bound hu.bound hu.bound hu.bound hd i n
      apply (mul_le_mul_of_nonneg_left (mul_le_mul (h.cub i n) hh (norm_nonneg _) hp.le)
        (by positivity)).trans
      linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ K*(fee b.m*M^3) by positivity)]
    have hf : freq n^(k+1)*‖if n = 0 then b.feed i d else 0‖ ≤ K := by
      by_cases h₀ : n = 0
      · simpa [h₀,freq] using h.feed i d hd
      simpa [h₀] using hp.le
    have hc' := le_mul_of_one_le_right hp.le (freq_one n)
    have hu₁ := hb d _ ((h.diag z hz i n).trans hc')
    have hu₂ := hb (d+1) _ (h.first i n d hd)
    have hu₃ := hb (d+2) _ ((h.second i n d hd).trans hc')
    rw [Coeff.load,truncate,ite_eq_left hd,Coeff.mix]
    have hp' : 0 ≤ freq n^(k+1) := by positivity
    apply (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans
      (add_le_add ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
        (add_le_add (norm_add_le ..) le_rfl)) le_rfl)) le_rfl)) hp').trans
    unfold tariff
    linarith only [hu₁,hu₂,hu₃,hc,hf]
  rw [Coeff.load,truncate,ite_eq_right hd,norm_zero,mul_zero]
  exact tariff_nn hp hm _

end Tracks
end DelayedHopf
