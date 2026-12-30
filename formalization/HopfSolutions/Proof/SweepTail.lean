module

public import HopfSolutions.Proof.SweepLow

/-! Stable tail estimates after paying half of the residual strip for displacement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Tracks Cells Passage Spectral Modulated
variable {a : Data} {b : Setup} {η r s c A B C D R L χ χ₀ K κ ρ Y w x y M : ℝ}
variable {X : Space} {i : Channel} {j : Side} {n : ℤ} {m k d : ℕ} {z t e ξ : ℂ}
variable {U V G H : ℂ → Jet} {F : Trace} {F₀ : Frame} {J : Jet} {S : Set ℂ}
variable {P : DiskFlow.Pair} {u : Trajectory} {A₀ : Waves} {W : Space → Factors} {v : Quad}
open Scaled Growth
variable {q : Bool}

lemma twisted_tail {T : Set ℤ} (hf : TailBound a η F t R B T) (hz : ‖z‖ ≤ R/2) :
    TailBound a η (fun w => twist a η z (F w)) t (R/2) B T := by
  let f (G : Trace) (r : ℝ) (n : ℤ) := if n ∈ T then
      (1+|(n:ℝ)|) * ∑ l ∈ offsets a η, Real.exp (r*|(l:ℝ)|)*‖band a η G t n l‖ else 0
  let G (w) := twist a η z (F w)
  have hu (n : ℤ) : f G (R/2) n ≤ f F R n := by
    unfold f
    split
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro l hl
      simp only [band,ite_eq_left hl,G,twist,off_at hl,norm_mul]
      apply (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (phase_bound hz l) (norm_nonneg _)) (Real.exp_pos _).le).trans_eq
      rw [mul_left_comm,← Real.exp_add,← add_mul,add_halves,mul_comm]
    exact le_rfl
  have hs := hf.1.of_nonneg_of_le (fun n => show 0 ≤ f G (R/2) n by unfold f; split <;> positivity) hu
  exact ⟨hs,(hs.tsum_le_tsum hu hf.1).trans hf.2⟩

lemma high_wall (q' : Section.Record a η χ x Y w R K u A₀ F P) (he : 0 < η) (hR : 0 < R)
    (ht : t ∈ strip x Y w) (hz : ‖z‖ ≤ R/2) (hr : r ∈ Icc 0 (R/2/2))
    (X : Space) (m : ℕ) (q : Bool) :
    Control m r freq (tail q η (seed a η X z m F t)) (2*(K*η)) := by
  have hb (e : ℂ) (he' : ‖e‖ ≤ R/2) (u) (hu : u ∈ strip x Y w) (T : Finset ℤ) :
      ∑ n ∈ T, freq n*pnorm m r (tail q η (seed a η X e m F u) .direct n) ≤ 2*(K*η) := by
    have h := q'.norm u hu
    have hh : TailBound a η F u R (K*η*‖scale η q‖) {n | high q n} := by
      cases q
      · simp only [scale,Bool.false_eq_true,ite_false,norm_pow,Complex.norm_real,
          Real.norm_eq_abs,abs_of_pos he,high_even]
        rw [show K*η*η^2 = K*η^3 by ring]
        exact h.2.2.2
      simp only [scale,ite_true,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
        high_odd]
      exact h.2.1
    -- The direct coefficients of the seed and the twisted entry are the same finite sum.
    simpa only [pnorm,tail,seed,entry,truncate,raw,initialJet,bandTaylor,Spectral.lift] using
      Edge.tail_at he (half_pos hR) hr.1 hr.2 X m (twisted_tail hh he') T
  rintro (_|_) T
  · exact hb _ hz _ ht T
  have hv := hb (conj z) (by simpa) _ (Section.strip_conj ht) (T.map (Equiv.neg ℤ).toEmbedding)
  rw [Finset.sum_map] at hv
  apply le_trans _ hv
  apply le_of_eq
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [seed_sym]
  change _ = freq (-n)*pnorm m r (tail q η (seed a η X (conj z) m F (conj t)) .direct (-n))
  simp only [freq,pnorm,line,Int.cast_neg,abs_neg,tail,high_neg,rev,Channel.other]
  by_cases hn : high q n <;> simp [hn]

end Sweep
end DelayedHopf
