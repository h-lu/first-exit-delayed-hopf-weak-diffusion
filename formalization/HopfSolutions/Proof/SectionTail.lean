module

public import HopfSolutions.Proof.SectionWall

/-! Two spare angular moments for the wall data, directly from the proven entrance envelope. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Section

open Contour Cells Late

variable {a : Data} {η B e χ h x Y w r K : ℝ} {F u : Trace} {t z : ℂ} {S : Set ℂ}
open Tracks Passage DiskFlow Metric
variable {m d : ℕ} {i : Channel} {n : ℤ} {A : Waves} {U : Pair}
  {v : Trajectory} {X : Space} {y M : ℝ}

lemma character (X : Space) (j : ℤ) (d : ℕ) :
    ‖charTaylor X j d‖ = |(j:ℝ)|^d / (d.factorial:ℝ) := by
  simp only [charTaylor,norm_div,norm_mul,norm_wave,norm_pow,Complex.norm_I,
    Complex.norm_intCast,Complex.norm_natCast,one_mul]

lemma character_bound (X : Space) (j : ℤ) (d : ℕ) (hr : 0 ≤ r) :
    ‖charTaylor X j d‖ * r^d ≤ Real.exp (r*|(j:ℝ)|) := by
  rw [character,div_mul_eq_mul_div,mul_comm _ (r^d),← mul_pow]
  exact Real.pow_div_factorial_le_exp _ (by positivity) _

lemma floor_le (hr : 0 < r) (hd : d ≤ m) : floorWeight r m ≤ r^d :=
  (pow_le_pow_of_le_one (lt_min zero_lt_one hr).le (min_le_left ..) hd).trans
    (pow_le_pow_left₀ (lt_min zero_lt_one hr).le (min_le_right ..) _)

lemma norm_band (a : Data) (η : ℝ) (F : Trace) (z : ℂ) (X : Space) (n : ℤ) (d : ℕ)
    (hr : 0 ≤ r) :
    ‖bandTaylor a η F z X n d‖ * r^d ≤ ∑ j ∈ offsets a η,
      Real.exp (r*|(j:ℝ)|)*‖F z (n*N a η+j)‖ := by
  unfold bandTaylor
  apply (mul_le_mul_of_nonneg_right (norm_sum_le ..) (pow_nonneg hr _)).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul,mul_assoc,mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (character_bound _ _ _ hr) (norm_nonneg _)

def mass (η r K : ℝ) := Real.sqrt η * K * Initial.mass r

lemma mass_pos (he : 0 < η) (hr : 0 < r) (hk : 0 < K) :
    0 < mass η r K := mul_pos (mul_pos (Real.sqrt_pos.mpr he) hk) (Initial.mass_pos hr)

namespace Record
variable (q : Record a η χ x Y w r K v A F U)
include q

lemma band_bound (hr : 0 < r) (hk : 0 < K) (hz : z ∈ strip x Y w) (X : Space) (n d) :
    freq n^4 * ‖bandTaylor a η F z X n d‖ * (r/2)^d ≤ mass η r K := by
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (norm_band _ _ _ _ _ _ _ (half_pos hr).le) (by positivity)).trans
  rw [Finset.mul_sum]
  have hh := (Initial.decay_sum (half_pos hr)).sum_le_tsum (offsets a η)
    (fun j _ => (Initial.decay_pos _ _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (show 0 ≤ Real.sqrt η*K by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have ht := q.size z hz (n*N a η+j)
  rw [E_at hj] at ht
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)
    (show 0 ≤ freq n ^4 by positivity)).trans
  let s := 1+|(n:ℝ)|+|(j:ℝ)|
  have hs : 0 < s := by unfold s; positivity
  have hn : freq n ≤ s := le_add_of_nonneg_right (abs_nonneg _)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (freq_pos n).le hn 4) (by positivity)).trans
  rw [← Initial.half_decay,Initial.decay]
  unfold s at *
  exact le_of_eq (by field_simp)

lemma entry_bound (hr : 0 < r) (hk : 0 < K) (he : 0 < η) (X : Space) (m : ℕ)
    (hz : z ∈ strip x Y w) :
    Gain 2 (entry a η X m F z) (mass η r K/floorWeight (r/2) m) := by
  have hm := mass_pos he hr hk
  have hp := floor_pos (half_pos hr) m
  intro i n d
  have ht := sqTail_pos n
  by_cases hd : d ≤ m
  · have hv : freq n^4 * ‖entry a η X m F z i n d‖ * (r/2)^d ≤ mass η r K := by
      cases i with
      | direct => simpa [entry,truncate,hd,initialJet] using q.band_bound hr hk hz X n d
      | reflected => simpa [entry,truncate,hd,initialJet,Tracks.freq] using
          q.band_bound hr hk (strip_conj hz) X (-n) d
    have hq := (mul_le_mul_of_nonneg_left (floor_le (half_pos hr) hd)
      (show 0 ≤ freq n^4 * ‖entry a η X m F z i n d‖ by positivity)).trans hv
    change _ ≤ _ * (1/freq n ^ 2)
    rw [mul_one_div,le_div_iff₀ (sq_pos_of_pos (freq_pos n)),le_div_iff₀ hp]
    exact le_trans (le_of_eq (by ring)) hq
  rw [entry,truncate,ite_eq_right hd,norm_zero,mul_zero]
  positivity
end Record

end Section
end DelayedHopf
