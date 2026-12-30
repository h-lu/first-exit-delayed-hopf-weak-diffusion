module

public import HopfSolutions.Proof.GrowthBarrier

/-! Removal of the angular cutoff and propagation of the true defect with a predetermined exponent. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Growth

open Tracks Passage Spectral

variable {x y t s r a' b' c A B C D L M : ℝ} {I : Set ℝ} {f g ρ : ℝ → ℝ}
variable {u : ℝ → ℂ} {z v w : ℂ} {m k d : ℕ} {i : Channel} {n : ℤ}
variable {P Q H : ℕ → ℂ} {U V : ℝ → ℕ → ℂ} {u₀ v₀ w₀ : Jet}
variable {a : Data} {b : Setup} {η χ χ₀ : ℝ} {X : Space} {F : Frame}
variable {S : Set ℂ} {J W : ℂ → Jet} {T : Finset ℤ} {p : ℤ → ℝ}

namespace Variation
variable (h : Variation a b η χ χ₀ X F S J W)
include h

lemma major_bound (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : Starts a b η F W A) :
    Major b η χ₀ F S W L (4*A) := by
  obtain ⟨M,hM,hm⟩ := h.major_exists hL
  have hi (d : ℕ) : Major b η χ₀ F S W L (4*A + (1/4)^d*M) := by
    induction d with
    | zero =>
      intro z hz i
      apply (hm z hz i).le
      exact mul_le_mul_of_nonneg_right (by simp [hA]) (factor_pos ..).le
    | succ d ih =>
      intro z hz i
      apply (h.improve hA (by positivity) hL ha ih z hz i).le
      exact mul_le_mul_of_nonneg_right (by rw [pow_succ]; linarith) (factor_pos ..).le
  intro z hz i T
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have hh := ((ht.mul_const M).const_add (4*A)).mul_const (factor χ₀ η F.left z.re)
  simp only [zero_mul,add_zero] at hh
  exact ge_of_tendsto hh (Eventually.of_forall (fun d => hi d z hz i T))

lemma full_control (hA : 0 ≤ A) (ha : Starts a b η F W A) (hz : z ∈ S) :
    Control (bigDegree b η) (F.rad b η z.re) freq (W z) (4*A*factor χ₀ η F.left z.re) := by
  intro i T
  let L := 1+∑ n ∈ T, freq n
  have hp : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (freq_pos _).le)
  apply le_trans _ (h.major_bound hA hp ha z hz i T)
  apply Finset.sum_le_sum
  intro n hn
  have hq : freq n ≤ L := (Finset.single_le_sum (f := freq) (fun _ _ => (freq_pos _).le)
    hn).trans (le_add_of_nonneg_left zero_le_one)
  rw [cap,min_eq_right hq]

lemma propagate (hA : 0 ≤ A) (ha : Starts a b η F W A) (hz : z ∈ S) :
    JetBound (bigDegree b η) (F.rad b η z.re) (8*A*factor χ₀ η F.left z.re) (W z) := by
  have hu := h.full_control hA ha hz
  apply from_finite (h.at_radius hz).le (h.short _ hz)
  intro T
  simp only [jet_eq,Finset.sum_add_distrib]
  exact (add_le_add (hu .direct T) (hu .reflected T)).trans_eq (by ring)
end Variation

def reserve (a : Data) (χ₀ B : ℝ) := B+amp χ₀*span a+1

lemma compensate {B : ℝ} (hh : 0 ≤ χ₀) (he : η ∈ Ioc 0 (1/8))
    (hy : y-x ≤ span a) :
    8*Real.exp (-reserve a χ₀ B/η)*factor χ₀ η x y ≤ Real.exp (-B/η) := by
  have ht := he.1
  have hi : 8 ≤ Real.exp (1/η) :=
    (show (8:ℝ) ≤ 1/η from (le_div_iff₀ ht).mpr (by linarith [he.2])).trans
      (by linarith [Real.add_one_le_exp (1/η)])
  unfold factor
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,reserve]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hy (amp_pos hh).le]

end Growth
end DelayedHopf
