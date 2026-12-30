module

public import HopfSolutions.Proof.Feed
public import HopfSolutions.Proof.TimeExtend
public import HopfSolutions.Proof.StripSums

/-! Fourier decay by analytic continuation of real translations on the circle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DiskFlow


open Initial
open Complex (I)

variable {k H : ℝ}

lemma shift_coeff (u : Space → ℂ) (m : ℤ) (x : ℝ) :
    fourierCoeff (fun X : Space => u (X + (x:Space))) m =
      move m x * fourierCoeff u m := by
  have he : move m x = fourier m (x:Space) := by
    rw [Band.wave_real,Complex.ofReal_mul,Complex.ofReal_intCast,move]
  rw [fourierCoeff,fourierCoeff,he,← integral_add_right_eq_self
    (fun X : Space => fourier (-m) X • u X) (x:Space),← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have hh : fourier m (x:Space)*fourier (-m) (x:Space) = 1 := by
    rw [← fourier_add,add_neg_cancel]
    simp
  dsimp only
  rw [Band.wave_add,smul_eq_mul,smul_eq_mul,← mul_assoc,mul_left_comm (fourier m _),hh,mul_one]

lemma approx_fourier {S : Set ℂ} (hS : IsCompact S) {u : ℂ → Space → ℂ}
    (hc : Continuous fun p : Space × S => u p.2 p.1)
    (ha : ∀ X, Approximable S fun z => u z X) (m : ℤ) :
    Approximable S fun z => fourierCoeff (u z) m := by
  apply Approximable.average (μ := AddCircle.haarAddCircle)
    (f := fun X z => fourier (-m) X * u z X) hS
  · exact ((fourier (-m) : Profile).continuous.comp continuous_fst).mul hc
  · exact Eventually.of_forall fun X => (Approximable.const _).mul (ha X) hS
  let _ := isCompact_iff_compactSpace.mp hS
  intro g
  exact g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

def dir (r : ℝ) (m : ℤ) : ℂ := if 0 ≤ m then -r*I else r*I

lemma dir_norm (r : ℝ) (hr : 0 < r) (m : ℤ) : ‖dir r m‖ = r := by
  unfold dir
  split <;> simp [abs_of_pos hr]

lemma dir_move (r : ℝ) (m : ℤ) : ‖move m (dir r m)‖ = Real.exp (r*|(m:ℝ)|) := by
  rw [move,Complex.norm_exp,dir]
  congr 1
  split
  · rename_i hm
    rw [abs_of_nonneg (show (0:ℝ) ≤ m by exact_mod_cast hm)]
    simp [Complex.mul_re,Complex.mul_im,mul_comm]
  rename_i hm
  rw [abs_of_nonpos (show (m:ℝ) ≤ 0 by exact_mod_cast (le_of_not_ge hm))]
  simp [Complex.mul_re,Complex.mul_im,mul_comm]

def Translates (k : ℝ) (u : ℂ → Space → ℂ) : Prop :=
  (Continuous fun p : Space × (Metric.closedBall (0:ℂ) k) => u p.2 p.1) ∧
  (∀ X, Approximable (Metric.closedBall 0 k) fun z => u z X) ∧
  (∀ (x : ℝ) (X : Space), u x X = u 0 (X + (x:Space)))

lemma fourier_decay {u : ℂ → Space → ℂ} (hk : 0 < k) (h : Translates k u)
    (hh : ∀ z, ‖z‖ ≤ k → ∀ X, ‖u z X‖ ≤ H) (m : ℤ) :
    ‖fourierCoeff (u 0) m‖ ≤ H * decay (k/2) m := by
  have hp := half_pos hk
  let z := dir (k/2) m
  have hz : z ∈ Metric.ball (0:ℂ) k := by
    rw [Metric.mem_ball,dist_zero_right,dir_norm _ hp]
    exact half_lt_self hk
  have hf := (approx_fourier (isCompact_closedBall ..) (u := u) h.1 h.2.1 m).analytic
    Metric.isOpen_ball Metric.ball_subset_closedBall
  have hg : Differentiable ℂ fun z => move m z * fourierCoeff (u 0) m := by
    unfold move
    fun_prop
  have he : fourierCoeff (u z) m = move m z * fourierCoeff (u 0) m :=
    Theta.real_germ hf (hg.differentiableOn.analyticOnNhd Metric.isOpen_ball)
      (convex_ball (0:ℂ) k).isPreconnected
      (x := 0) (by simp [hk]) (Eventually.of_forall fun y => by
        rw [show u y = fun X => u 0 (X+(y:Space)) from funext (h.2.2 y)]
        exact shift_coeff _ _ _) hz
  have hn : ‖fourierCoeff (u z) m‖ ≤ H := by
    have h' : ∀ᵐ X ∂AddCircle.haarAddCircle, ‖fourier (-m) X • u z X‖ ≤ H :=
      Eventually.of_forall fun X => by
        rw [norm_smul,norm_wave,one_mul]
        exact hh z (by rw [dir_norm _ hp]; exact (half_lt_self hk).le) X
    simpa [fourierCoeff] using norm_integral_le_of_norm_le_const h'
  rw [he,norm_mul,dir_move,mul_comm] at hn
  rw [decay,neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact hn

end DiskFlow
end DelayedHopf
