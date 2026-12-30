module

public import HopfSolutions.Proof.ScaledBands

/-! The high even and odd tails at the left wall, including both reflected sequences. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Edge

open Passage Taylor Tracks Growth Carrier

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {u : Trajectory} {U : DiskFlow.Pair} {F : Trace} {m d : ℕ} {n : ℤ}
variable {f g : ℤ → ℂ}
open Scaled

variable {q : Bool}

lemma tail_at (he : 0 < η) (hR : 0 < R)
    (hr : 0 ≤ r) (hv : r ≤ R/2) (X : Space) (m : ℕ)
    (h : TailBound a η F t R (B*‖scale η q‖) {n | high q n}) (S : Finset ℤ) :
    ∑ n ∈ S, freq n*pnorm m r (tail q η (entry a η X m F t) .direct n) ≤ 2*B := by
  have hp : 0 < ‖scale η q‖ := by cases q <;> simp [scale]; all_goals positivity
  let g n := ∑ j ∈ offsets a η, Real.exp (R*|(j:ℝ)|)*‖band a η F t n j‖
  have hg n : 0 ≤ g n := by dsimp [g]; positivity
  let f n := if high q n then freq n*g n else 0
  have hf n : 0 ≤ f n := by
    unfold f; split
    · exact mul_nonneg (freq_pos _).le (hg _)
    exact le_rfl
  have hu : ∑ n ∈ S, f n ≤ B*‖scale η q‖ :=
    (h.1.sum_le_tsum _ (fun n _ => hf n)).trans h.2
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [Finset.sum_mul,mul_assoc 2]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu zero_le_two)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  by_cases hn : high q n
  · have hb (d : ℕ) (hd : d ≤ m) :
        ‖tail q η (entry a η X m F t) .direct n d‖*R^d ≤ g n/‖scale η q‖ := by
      simp only [tail,ite_eq_left hn,entry,truncate,ite_eq_left hd,initialJet,norm_div]
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hp.le
      apply (Section.norm_band _ _ _ _ _ _ _ hR.le).trans_eq
      exact Finset.sum_congr rfl fun j hj => by rw [band,ite_eq_left hj]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pbound hR hr hv hb) (freq_pos _).le) hp.le).trans_eq
    rw [show f n = freq n*g n by simp [f,hn]]
    field_simp
  simp [tail,hn,pnorm,f]

lemma tail_rev (a : Data) (η r : ℝ) (X : Space) (m : ℕ)
    (F : Trace) (t : ℂ) (q : Bool) (n : ℤ) :
    freq n*pnorm m r (tail q η (entry a η X m F t) .reflected n) =
    freq (-n)*pnorm m r (tail q η (entry a η X m F (conj t)) .direct (-n)) := by
  simp only [freq,pnorm,Int.cast_neg,abs_neg,tail,high_neg,entry,truncate,initialJet]
  congr 1
  exact Finset.sum_congr rfl fun d hd => by
    simp only [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hd))]
    by_cases h : high q n <;> simp [h]

lemma start_tail (he : 0 < η) (hR : 0 < R) (hr : 0 ≤ r) (hv : r ≤ R/2)
    (q' : Section.Record a η χ x Y w R K u A F U) (ht : t ∈ strip x Y w)
    (X : Space) (m : ℕ) (q : Bool) :
    Control m r freq (tail q η (entry a η X m F t)) (2*(K*η)) := by
  have hb (z) (hz : z ∈ strip x Y w) : TailBound a η F z R (K*η*‖scale η q‖) {n | high q n} := by
    have h := q'.norm z hz
    cases q
    · simp only [scale,Bool.false_eq_true,ite_false,norm_pow,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos he,high_even]
      rw [show K*η*η^2 = K*η^3 by ring]
      exact h.2.2.2
    simp only [scale,ite_true,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      high_odd]
    exact h.2.1
  rintro (_|_) S
  · exact tail_at he hR hr hv X m (hb t ht) S
  have h := tail_at he hR hr hv X m (hb _ (Section.strip_conj ht))
    (S.map (Equiv.neg ℤ).toEmbedding)
  rw [Finset.sum_map] at h
  apply le_trans _ h
  exact le_of_eq (Finset.sum_congr rfl fun n _ => tail_rev a η r X m F t q n)

end Edge
end DelayedHopf
