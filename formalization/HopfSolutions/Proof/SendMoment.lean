module

public import HopfSolutions.Proof.FinishUniform

/-! Finite angular estimates pass to limits and give actual convergence in ℓ¹. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

variable {ι : Type*} {l : Filter ι} {l₀ : ι → ℤ → ℂ} {h : ι → ℝ}

lemma moment_iff : Moment f K ↔ Estimate 1 f K := by
  constructor
  · exact fun hh => Estimate.bound hh.1 hh.2 zero_le_one (fun n => by rw [mul_one]; exact le_rfl)
  intro hh
  simpa only [mul_one,freq,Moment] using And.intro (hh.sum zero_le_one) (hh.total zero_le_one)

lemma estimate_limit [l.NeBot] (hu : ∀ n, Tendsto (fun x => l₀ x n) l (𝓝 (f n)))
    (hb : Tendsto h l (𝓝 K)) (hh : ∀ᶠ x in l, Estimate 1 (l₀ x) (h x)) :
    Estimate 1 f K := by
  intro T
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum T fun n _ =>
    ((hu n).norm.const_mul (freq n)).mul_const 1) hb ?_
  exact hh.mono (fun _ h' => h' T)

def band (k : ℕ) := Finset.Icc (-(k:ℤ)) (k:ℤ)

lemma tail_bound (hf : Estimate 1 f K) (k : ℕ) :
    (∑' n, ‖f n‖) ≤ (∑ n ∈ band k, ‖f n‖) + K/(1+k) := by
  apply Real.tsum_le_of_sum_le (fun n => norm_nonneg _)
  intro T
  rw [← Finset.sum_inter_add_sum_sdiff T (band k)]
  apply add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right)
    (fun _ _ _ => norm_nonneg _))
  rw [le_div_iff₀ (by positivity),Finset.sum_mul]
  apply le_trans _ (hf (T \ band k))
  apply Finset.sum_le_sum
  intro n hn
  have ht := (Finset.mem_sdiff.mp hn).2
  rw [band,Finset.mem_Icc] at ht
  have he : (k:ℤ) ≤ |n| := le_of_not_ge (fun h' => ht (abs_le.mp h'))
  rw [mul_one,mul_comm ‖f n‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold freq
  exact add_le_add le_rfl (by exact_mod_cast he)

def vector (f : ℤ → ℂ) : Modes :=
  if h : Summable f then Arc.pack h else 0

lemma vector_eq (hf : Summable f) : (vector f : ℤ → ℂ) = f := by
  rw [vector,dite_eq_left hf]
  rfl

lemma converge [l.NeBot] (hp : ∀ᶠ x in l, Estimate 1 (l₀ x) K)
    (hu : ∀ n, Tendsto (fun x => l₀ x n) l (𝓝 (f n))) :
    Tendsto (fun x => vector (l₀ x)) l (𝓝 (vector f)) := by
  have hf := estimate_limit hu tendsto_const_nhds hp
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨k,hk⟩ := exists_nat_gt ((K+K)/(ε/2))
  have hv : (K+K)/(1+k) < ε/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (half_pos he)).mp hk,he]
  have ht : Tendsto (fun x => ∑ n ∈ band k, ‖l₀ x n - f n‖) l (𝓝 0) := by
    simpa using tendsto_finsetSum (band k) (fun n _ => ((hu n).sub_const (f n)).norm)
  filter_upwards [hp,ht.eventually (gt_mem_nhds (half_pos he))] with w hw hh
  rw [dist_eq_norm,Arc.norm_eq]
  simp only [Arc.sub_apply,vector_eq (hw.summed zero_lt_one),vector_eq (hf.summed zero_lt_one)]
  apply (tail_bound (hw.sub hf zero_le_one) k).trans_lt
  simp only [Pi.sub_apply]
  linarith only [hv,hh]

end Emission
end DelayedHopf
