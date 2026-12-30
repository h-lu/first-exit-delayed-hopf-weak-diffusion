module

public import HopfSolutions.Proof.ModSupply

/-! Exponential estimate of the full shifted source outside its prescribed zero harmonic. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Modulated

open Tracks Cells Wiener Spectral
variable {a : Data} {η r s b A B C D R L χ χ₀ K : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j l n : ℤ} {m k d : ℕ} {w z t e : ℂ} {F : Trace}
variable {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}
open Initial

def center (a : Data) (X : Space) (z : ℂ) (d : ℕ) (n : ℤ) :=
  if n = 0 then supply a X z .direct d else 0

lemma source_term (ha : a.Valid) (hr : r ∈ Ioc 0 a.σ) (hn : 0 < N a η) (hz : ‖z‖ ≤ r/8)
    (X : Space) (d : ℕ) (j : ℤ) :
    Estimate ((r/8)^d) (fun n => piece a η X (twist a η z (src a)) d j n -
      spike 0 (src a j * phase z j * charTaylor X j d) n)
      (2*a.μ*leak a η r*(freq j*decay (a.σ/2) j)) := by
  have hp := ha.μ_pos
  have hh := hr.1
  have hl := leak_pos a η r
  have hd := decay_pos (a.σ/2) j
  have hj := freq_pos j
  by_cases hm : j ∈ offsets a η
  · have e : piece a η X (twist a η z (src a)) d j = spike 0 (src a j * phase z j * charTaylor X j d) := by
      have h₁ := index_at hm 0
      have h₂ := off_at hm 0
      simp only [zero_mul,zero_add] at h₁ h₂
      rw [piece,twist,h₁,h₂]
    simp only [e,sub_self]
    exact (zero _).le (by positivity)
  have hb (l n : ℤ) (hc : |(l:ℝ)| ≤ |(j:ℝ)|) (ht : freq n ≤ freq j) :
      Estimate ((r/8)^d) (spike n (src a j * phase z l * charTaylor X l d))
        (a.μ*leak a η r*(freq j*decay (a.σ/2) j)) := by
    apply (spike_est _ _ (by positivity)).le
    rw [norm_mul,norm_mul,mul_assoc,mul_assoc,mul_assoc,src,Complex.norm_real,Real.norm_of_nonneg (ha.fhat_pos j).le]
    have hq' := mul_le_mul (phase_bound hz l) (Section.character_bound X l d
      (show 0 ≤ r/8 by positivity)) (by positivity) (by positivity)
    rw [← Real.exp_add] at hq'
    have hjp := ha.fhat_pos j
    apply (mul_le_mul ht (mul_le_mul (fhat_le ha j) hq' (by positivity) (by positivity))
      (by positivity) hj.le).trans
    rw [mul_assoc a.μ,← Real.exp_add]
    unfold leak decay
    have hz : -a.σ*|(j:ℝ)|+(r/8*|(l:ℝ)| + r/8*|(l:ℝ)|) ≤ -(r/8)*(N a η:ℝ)+-(a.σ/2)*|(j:ℝ)| := by
      linarith only [mul_le_mul_of_nonneg_left hc hh.le,mul_le_mul_of_nonneg_left (Late.away hn hm) hh.le,
        mul_le_mul_of_nonneg_right hr.2 (abs_nonneg (j:ℝ)),mul_nonneg hh.le (abs_nonneg (j:ℝ))]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) hp.le) hj.le).trans_eq
    rw [Real.exp_add]; ring
  have hv := hb _ _ (depth_zero hn j) (index_freq hn j)
  have hw := hb _ 0 le_rfl (by simp [freq])
  unfold piece twist
  exact (hv.sub hw (by positivity)).le (le_of_eq (by ring))

theorem source_error (ha : a.Valid) (hr : r ∈ Ioc 0 a.σ) (hn : 0 < N a η) (hz : ‖z‖ ≤ r/8)
    (X : Space) (d : ℕ) :
    Estimate ((r/8)^d) (lift a η X (twist a η z (src a)) d - center a X z d) (sourceBound a * leak a η r) := by
  have hs (n : ℤ) :
      HasSum (fun j => spike 0 (src a j * phase z j * charTaylor X j d) n) (center a X z d n) := by
    by_cases hh : n = 0
    · simpa only [center,hh,spike_at,ite_true,supply,Channel.coeff,id_eq,sample] using
        (summed (source_strip ha) (show ‖z‖ ≤ a.σ/2/2 by linarith [hr.1,hr.2])
          (half_pos ha.σ_pos) X d).hasSum
    simp [center,hh,spike_at,hasSum_zero]
  have hp := hr.1
  have hm := (first_sum (half_pos ha.σ_pos)).hasSum
  refine (Estimate.series (u := fun j n => piece a η X (twist a η z (src a)) d j n -
    spike 0 (src a j * phase z j * charTaylor X j d) n)
    (fun n => (pieceSum hn X (twist a η z (src a)) d n).sub (hs n))
    (hm.mul_left (2*a.μ*leak a η r)) (by positivity)
    (Modulated.source_term ha hr hn hz X d)).le ?_
  unfold sourceBound firstMass
  exact le_of_eq (by ring)

end Modulated
end DelayedHopf
