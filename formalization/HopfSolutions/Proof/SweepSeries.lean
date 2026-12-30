module

public import HopfSolutions.Proof.SweepConstruct

/-! Uniform Fourier evaluation of a holomorphic strip error along a moving point. -/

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
open Metric
variable {g : ℂ → ℤ → ℂ}

lemma sample_analytic (hr : 0 < R) (hs : s ≤ R/2/2)
    (hg : ∀ l, AnalyticOnNhd ℂ (fun z => g z l) (ball (0:ℂ) s))
    (hb : ∀ z ∈ ball (0:ℂ) s, StripBound R B (g z)) (X : Space) (d : ℕ) :
    AnalyticOnNhd ℂ (fun z => sample (g z) X z d) (ball (0:ℂ) s) := by
  have h (l : ℤ) : DifferentiableOn ℂ (fun z => g z l * Modulated.phase z l * charTaylor X l d)
      (ball (0:ℂ) s) := by
    have hd := (hg l).differentiableOn
    unfold Modulated.phase
    fun_prop
  refine (Complex.differentiableOn_tsum_of_summable_norm
    (((Initial.decay_sum (half_pos hr)).mul_left B).div_const ((R/2/2)^d)) h
      isOpen_ball ?_).analyticOnNhd isOpen_ball
  intro l z hz
  have hc := hb z hz
  have hp : Real.exp (R*|(l:ℝ)|)*‖g z l‖ ≤ B :=
    (hc.1.le_tsum l (fun _ _ => by positivity)).trans hc.2
  apply (major ((mem_ball_zero_iff.mp hz).le.trans hs) (half_pos hr) (g z) X d l).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right hp (Initial.decay_pos _ _).le)
  rw [mul_right_comm,Initial.decay,← Real.exp_add]
  exact le_of_eq (by congr 2; ring)

lemma finite_sample (a : Data) (η : ℝ) (F : Trace) (t : ℂ) (n : ℤ) (z ξ : ℂ)
    (X : Space) (d : ℕ) :
    HasSum (fun l => (band a η F t n l/z * Modulated.phase ξ l) * charTaylor X l d)
      (lift a η X (twist a η ξ (F t)) d n/z) := by
  have h : ∀ l ∉ offsets a η, (band a η F t n l/z * Modulated.phase ξ l) * charTaylor X l d = 0 := by
    intro l hl
    simp [band,hl]
  convert hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) h using 1
  rw [lift,Finset.sum_div]
  exact Finset.sum_congr rfl fun l hl => by rw [band,ite_eq_left hl,twist,off_at hl]; ring

end Sweep
end DelayedHopf
