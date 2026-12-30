module

public import HopfSolutions.Proof.FastEquation

/-! Absolute convergence of the prescribed source and its polynomial bound on a spare disk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Fast

open Tracks Passage Spectral
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s t T A M D : ℝ}
variable {z c : ℂ} {I : Set ℝ} {i : Channel} {X : Space} {m d : ℕ} {n : ℤ}
variable {J P Q : Jet} {U V W : ℝ → Jet} {p q : ℤ → ℝ}
variable {F : System}

open Scaled

def forcingCost (a : Data) := 2*(a.μ*Initial.mass a.σ)

lemma forcing_pos (ha : a.Valid) : 0 < forcingCost a := by
  have := Initial.mass_pos ha.σ_pos
  have := ha.μ_pos
  unfold forcingCost
  positivity

lemma source_series (ha : a.Valid) (X : Space) (d : ℕ) :
    Summable (fun j : ℤ => (fhat a j:ℂ)*charTaylor X j d) ∧
    ‖sourceTaylor a X d‖*(a.σ/2)^d ≤ a.μ*Initial.mass a.σ := by
  have hs : StripBound (a.σ/2) (a.μ*Initial.mass a.σ) (Spectral.src a) := by
    apply Initial.strip_of ha.σ_pos
    intro j
    rw [Spectral.src,Complex.norm_real,Real.norm_of_nonneg (ha.fhat_pos j).le]
    exact fhat_le ha j
  exact Edge.series hs (half_pos ha.σ_pos) X d

lemma source_pnorm (ha : a.Valid) (hr : r ∈ Icc 0 (a.σ/4)) (X i m) :
    pnorm m r (source a X i) ≤ forcingCost a := by
  apply Edge.pbound (half_pos ha.σ_pos) hr.1 (by linarith [hr.2])
  intro d _
  rw [source,coeff_abs]
  exact (source_series ha X d).2

lemma feed_control {f : Channel → ℕ → ℂ} (hf : ∀ i, pnorm m r (f i) ≤ H)
    (hp : 0 ≤ H) (a η χ z) :
    Control m r (fun _ => 1) (coefficients a η χ z f).feed (η^2*H) := by
  intro i S
  have he (n : ℤ) (hn : n ≠ 0) :
      1 * pnorm m r (fun d => line (coefficients a η χ z f).feed i d n) = 0 := by
    simp [line,coefficients,hn,pnorm]
  by_cases hz : (0:ℤ) ∈ S
  · rw [Finset.sum_eq_single_of_mem 0 hz (fun n _ hn => he n hn),one_mul]
    have h₁ : (fun d => line (coefficients a η χ z f).feed i d 0) = (η:ℂ)^2 • f i := by
      funext d; simp [line,coefficients]
    rw [h₁,pnorm_scale,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact mul_le_mul_of_nonneg_left (hf i) (sq_nonneg _)
  rw [Finset.sum_eq_zero (fun n hn => he n (ne_of_mem_of_not_mem hn hz))]
  positivity

lemma norm_second (ha : a.Valid) (he : 0 < η) (i) :
    ‖diffusion a η i‖ ≤ unitCost a * η^3 := by
  have hl := dxx_bound ha he i 0
  rw [dxx,norm_mul] at hl
  exact (le_mul_of_one_le_left (norm_nonneg _) (ZeroMode.velocity_norm ha i)).trans hl

end Fast
end DelayedHopf
