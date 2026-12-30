module

public import HopfSolutions.Proof.RebuildSum

/-! Regrouping the full Fourier series by its balanced cells in the reconstruction at entry. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Rebuild

open Growth Tracks Passage Spectral Wiener Cells

variable {a : Data} {b : Setup} {η χ r R Z x y t s A B C D K : ℝ}
variable {m d k : ℕ} {i : Channel} {n j : ℤ} {X : Space} {P Q : ℕ → ℂ}
variable {p q : ℤ → ℂ} {u v : Jet} {J W : ℂ → Jet} {z w : ℂ}
variable {N₀ : ℤ} {F G H : ℕ → ℤ → ℂ}

def packet (a : Data) (η : ℝ) (X : Space) (Z : ℝ) (p : ℤ → ℂ) (d : ℕ) (j : ℤ) :=
  phase (N a η) X Z (index a η j) * (p j * charTaylor X (off a η j) d)

lemma packet_sum (hn : 0 < N a η) (hp : Summable p) (X : Space) (Z : ℝ) (d : ℕ) :
    HasSum (packet a η X Z p d) (synth (N a η) X Z (lift a η X p d)) := by
  have hs : Summable (packet a η X Z p d) := by
    refine (pieceNorm hn hp X d).of_norm_bounded (fun j => ?_)
    rw [packet,norm_mul,phase_norm,one_mul,piece,spike_norm]
  rw [hs.hasSum_iff]
  apply (hs.hasSum.tsum_fiberwise (index a η)).unique
  apply (synth_sum (lift_sum hn hp X d) (N a η) X Z).congr_fun
  intro n
  rw [_root_.tsum_subtype]
  have ht := ((pieceSum hn X p d n).mul_left (phase (N a η) X Z n)).tsum_eq
  refine (tsum_congr (fun j => ?_)).trans ht
  by_cases hh : index a η j = n
  · simp [Set.indicator,hh,packet,piece,spike_at]
  simp [Set.indicator,hh,Ne.symm hh,piece,spike_at]

def approximation (a : Data) (η : ℝ) (X : Space) (Z : ℝ) (p : ℤ → ℂ) (m : ℕ) (j : ℤ) :=
  phase (N a η) X Z (index a η j) * (p j * eval m Z (charTaylor X (off a η j)))

lemma approximation_sum (hn : 0 < N a η) (hp : Summable p) (X : Space) (Z : ℝ) (m : ℕ) :
    HasSum (approximation a η X Z p m) (value m (N a η) X Z (lift a η X p)) := by
  have h := hasSum_sum (s := Finset.range (m+1))
    (f := fun d j => packet a η X Z p d j * (Z:ℂ)^d)
    (a := fun d => synth (N a η) X Z (lift a η X p d)*(Z:ℂ)^d)
    (fun d _ => (packet_sum hn hp X Z d).mul_right _)
  apply h.congr_fun
  intro j
  simp only [approximation,eval,packet,Finset.mul_sum,mul_assoc]

lemma approximation_diff (hn : 0 < N a η) (hZ : |Z| ≤ R/2) (p X m j) :
    ‖approximation a η X Z p m j - p j * fourier j (X+(Z:Space))‖ ≤
      ‖p j‖ * Real.exp (R*depth a η j)*(1/2)^m := by
  have ht : fourier j (X+(Z:Space)) = phase (N a η) X Z (index a η j) *
      fourier (off a η j) (X+(Z:Space)) :=
    (congrArg (fun n => fourier n (X+(Z:Space))) (decomp hn j).symm).trans fourier_add
  rw [approximation,ht,mul_left_comm (p j),← mul_sub,← mul_sub,norm_mul,phase_norm,
    one_mul,norm_mul,mul_assoc ‖p j‖]
  exact mul_le_mul_of_nonneg_left (char_tail hZ ..) (norm_nonneg _)


theorem initial_error (hn : 0 < N a η) (hr : 0 < r) (hZ : |Z| ≤ r/4)
    (hp : Envelope a η r A p) (hw : HasSum (fun j => p j * fourier j (X+(Z:Space))) w)
    (m : ℕ) :
    ‖value m (N a η) X Z (lift a η X p) - w‖ ≤ A*Cells.alg*(1/2)^m := by
  have ht := (approximation_sum hn (hp.summed hn hr) X Z m).sub hw
  have he := E_cover hn (half_pos hr).le
  have hh := (he.sum.hasSum.mul_left A).mul_right ((1/2)^m)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he.mass hp.pos) (by positivity : (0:ℝ) ≤ (1/2)^m))
  apply ht.norm_le_of_bounded hh
  intro j
  apply (approximation_diff hn (R := r/2) (by linarith) p X m j).trans
  have hb := hp.weight j (r/2)
  rw [show r-r/2 = r/2 by ring] at hb
  exact mul_le_mul_of_nonneg_right hb (by positivity)

lemma force_sum (ha : a.Valid) (X : Space) (Z : ℝ) (m : ℕ) :
    HasSum (fun j => (fhat a j:ℂ) * eval m Z (charTaylor X j))
      (eval m Z (sourceTaylor a X)) := by
  have h := hasSum_sum (s := Finset.range (m+1))
    (f := fun d j => (fhat a j:ℂ) * charTaylor X j d * (Z:ℂ)^d)
    (a := fun d => sourceTaylor a X d * (Z:ℂ)^d)
    (fun d _ => (source_taylor ha X d).hasSum.mul_right _)
  apply h.congr_fun
  intro j
  simp only [eval,Finset.mul_sum,mul_assoc]

lemma force_tail (ha : a.Valid) (hZ : |Z| ≤ a.σ/4) (X : Space) (m : ℕ) :
    ‖eval m Z (sourceTaylor a X) - DelayedHopf.forcing a (X+(Z:Space))‖ ≤
      a.μ * Initial.mass a.σ * (1/2)^m := by
  have ht := (force_sum ha X Z m).sub (source_hasSum ha (X+(Z:Space)))
  have hh := ((Initial.decay_sum (half_pos ha.σ_pos)).hasSum.mul_left a.μ).mul_right ((1/2)^m)
  apply ht.norm_le_of_bounded hh
  intro j
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (ha.fhat_pos j).le]
  apply (mul_le_mul (fhat_le ha j)
    (char_tail (R := a.σ/2) (by linarith) X j m)
    (norm_nonneg _) ((ha.fhat_pos j).le.trans (fhat_le ha j))).trans_eq
  rw [← Initial.half_decay,Initial.decay]
  ring

end Rebuild
end DelayedHopf
