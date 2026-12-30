module

public import HopfSolutions.Proof.SpectralTriple

/-! Mismatch between the full physical source and its forced zero harmonic. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spectral

open Tracks Cells Wiener

variable {a : Data} {η r s t b A B C D R L : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j n : ℤ} {m k d : ℕ} {w z : ℂ} {F : Trace}

open Initial

def src (a : Data) (j : ℤ) : ℂ := fhat a j

def central (a : Data) (X : Space) (d : ℕ) (n : ℤ) :=
  if n = 0 then sourceTaylor a X d else 0

def sourceBound (a : Data) := 2*a.μ*firstMass (a.σ/2)

lemma index_freq (hn : 0 < N a η) (j : ℤ) : freq (index a η j) ≤ freq j :=
  add_le_add le_rfl (idx_zero hn j)

lemma source_term (ha : a.Valid) (hr : r ∈ Ioc 0 a.σ) (hn : 0 < N a η)
    (X : Space) (d : ℕ) (j : ℤ) :
    Estimate ((r/8)^d) (fun n => piece a η X (src a) d j n -
      spike 0 (src a j * charTaylor X j d) n)
      (2*a.μ*leak a η r*(freq j*decay (a.σ/2) j)) := by
  have hp := ha.μ_pos
  have hh := hr.1
  have hl := leak_pos a η r
  have hd := decay_pos (a.σ/2) j
  have hj := freq_pos j
  by_cases hm : j ∈ offsets a η
  · have e : piece a η X (src a) d j = spike 0 (src a j * charTaylor X j d) := by
      have h₁ := index_at hm 0
      have h₂ := off_at hm 0
      simp only [zero_mul,zero_add] at h₁ h₂
      rw [piece,h₁,h₂]
    simp only [e,sub_self]
    exact (zero _).le (by positivity)
  have hb (l n : ℤ) (hc : |(l:ℝ)| ≤ |(j:ℝ)|) (ht : freq n ≤ freq j) :
      Estimate ((r/8)^d) (spike n (src a j * charTaylor X l d))
        (a.μ*leak a η r*(freq j*decay (a.σ/2) j)) := by
    apply (spike_est _ _ (by positivity)).le
    rw [norm_mul,mul_assoc,mul_assoc,src,Complex.norm_real,Real.norm_of_nonneg (ha.fhat_pos j).le]
    have hq := (Section.character_bound X l d (show 0 ≤ r/8 by positivity)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc (by positivity)))
    have hjp := ha.fhat_pos j
    apply (mul_le_mul ht (mul_le_mul (fhat_le ha j) hq (by positivity) (by positivity))
      (by positivity) hj.le).trans
    rw [mul_assoc a.μ,← Real.exp_add]
    unfold leak decay
    have hz : -a.σ*|(j:ℝ)|+r/8*|(j:ℝ)| ≤ -(r/8)*(N a η:ℝ)+-(a.σ/2)*|(j:ℝ)| := by
      linarith only [mul_le_mul_of_nonneg_left (Late.away hn hm) hh.le,
        mul_le_mul_of_nonneg_right hr.2 (abs_nonneg (j:ℝ)),mul_nonneg hh.le (abs_nonneg (j:ℝ))]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) hp.le) hj.le).trans_eq
    rw [Real.exp_add]; ring
  have hv := hb _ _ (depth_zero hn j) (index_freq hn j)
  have hw := hb _ 0 le_rfl (by simp [freq])
  exact (hv.sub hw (by positivity)).le (le_of_eq (by ring))

theorem source_error (ha : a.Valid) (hr : r ∈ Ioc 0 a.σ) (hn : 0 < N a η)
    (X : Space) (d : ℕ) :
    Estimate ((r/8)^d) (lift a η X (src a) d - central a X d) (sourceBound a * leak a η r) := by
  have hs (n : ℤ) :
      HasSum (fun j => spike 0 (src a j * charTaylor X j d) n) (central a X d n) := by
    by_cases hh : n = 0
    · simpa [central,hh,spike_at,sourceTaylor,src] using (source_taylor ha X d).hasSum
    simp [central,hh,spike_at,hasSum_zero]
  have hp := hr.1
  have hm := (first_sum (half_pos ha.σ_pos)).hasSum
  refine (Estimate.series (u := fun j n => piece a η X (src a) d j n -
    spike 0 (src a j*charTaylor X j d) n)
    (fun n => (pieceSum hn X (src a) d n).sub (hs n))
    (hm.mul_left (2*a.μ*leak a η r)) (by positivity)
    (source_term ha hr hn X d)).le ?_
  unfold sourceBound firstMass
  exact le_of_eq (by ring)

end Spectral
end DelayedHopf
