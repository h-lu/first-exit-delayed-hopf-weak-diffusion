module

public import HopfSolutions.Proof.PacketLimit
public import HopfSolutions.Proof.AxisExclude

/-! Nonvanishing at a positive limiting maximum and nonflatness of the limiting clock. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Packet

open Complex (I)

variable {a : Data} {ξ α : ℝ}

lemma wave_simple (ha : a.Valid) {z : ℂ} (hz : wave a ξ α z = 0) :
    deriv (wave a ξ α) z ≠ 0 := by
  have hw := Complex.ofReal_ne_zero.mpr (W_pos ha ξ).ne'
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  let u := z/(2*π) + b a ξ α
  have hh : jacobiTheta₂ u (τ a) = 0 := (mul_eq_zero.mp hz).resolve_left hw
  have hn := Theta.simple (τ_pos ha) hh
  have hd := (differentiableAt_jacobiTheta₂_fst u (τ_pos ha)).hasDerivAt.comp z
    (((hasDerivAt_id' z).div_const (2*π:ℂ)).add_const (b a ξ α))
  have he : HasDerivAt (wave a ξ α) _ z := hd.const_mul (W a ξ:ℂ)
  rw [he.deriv]
  exact mul_ne_zero hw (mul_ne_zero hn (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hp)))

def height (f : ℂ → ℂ) (x : ℝ) := Clock.speed (‖f x‖^2) (‖f (-x)‖^2)

lemma at_max {x : ℝ} (ha : a.Valid) (hp : 0 < height (wave a ξ α) x)
    (hm : ∀ y, height (wave a ξ α) y ≤ height (wave a ξ α) x) :
    0 < ‖wave a ξ α x‖^2 ∧ 0 < ‖wave a ξ α (-x)‖^2 := by
  let f := wave a ξ α
  let g := fun z => f (-z)
  have hf : Differentiable ℂ f := wave_diff ha _ _
  have hg : Differentiable ℂ g := hf.comp differentiable_id.neg
  have hs : 0 < ‖f x‖^2 + ‖g x‖^2 := by
    have hh : 0 < 3*(‖f x‖^2 + ‖g x‖^2) :=
      hp.trans_le (Clock.speed_bounds (sq_nonneg _) (sq_nonneg _)).2
    linarith
  have h1 : ∀ y : ℝ, Clock.speed (‖f y‖^2) (‖g y‖^2) ≤ Clock.speed (‖f x‖^2) (‖g x‖^2) := hm
  have h2 : ∀ y : ℝ, Clock.speed (‖g y‖^2) (‖f y‖^2) ≤ Clock.speed (‖g x‖^2) (‖f x‖^2) := by
    intro y
    rw [Clock.speed,Clock.speed,Slit.blowup_comm,Slit.blowup_comm (‖g x‖^2)]
    exact h1 y
  constructor
  · suffices f x ≠ 0 from pow_pos (norm_pos_iff.mpr this) _
    intro hz
    have hq : 0 < ‖g x‖^2 := by simpa [hz] using hs
    exact Theta.no_axis hg hf hq hz (wave_simple ha hz) h2
  suffices g x ≠ 0 from pow_pos (norm_pos_iff.mpr this) _
  intro hz
  have hh : 0 < ‖f x‖^2 := by simpa [hz] using hs
  have hd : deriv g x ≠ 0 := by
    have h : HasDerivAt g _ (x:ℂ) := (hf (-x)).hasDerivAt.comp (x:ℂ) (hasDerivAt_id' (x:ℂ)).neg
    rw [h.deriv]
    exact mul_ne_zero (wave_simple ha hz) (by norm_num)
  exact Theta.no_axis hf hg hh hz hd h1

lemma nonconstant (ha : a.Valid) (x t : ℝ) :
    ¬ ∀ᶠ y : ℝ in 𝓝 x, 0 < ‖wave a ξ α y‖^2 ∧ 0 < ‖wave a ξ α (-y)‖^2 ∧
        blowup (‖wave a ξ α y‖^2) (‖wave a ξ α (-y)‖^2) = t := by
  intro h
  have hp := mul_pos zero_lt_two Real.pi_pos
  have hm : Tendsto (fun y => y * (2*π)) (𝓝 (x/(2*π))) (𝓝 x) := by
    simpa [div_mul_cancel₀ _ hp.ne'] using
      (tendsto_id : Tendsto (fun y => y) (𝓝 (x/(2*π))) (𝓝 (x/(2*π)))).mul_const (2*π)
  apply Theta.nonconstant (τ_pos ha) (law ha ξ α) (zero _ _ _) (t := t) (x/(2*π))
  filter_upwards [hm.eventually h] with y hy
  have hn : (2:ℂ) * π ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  simpa only [wave,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_div_cancel_right₀ _ hn,
    neg_div] using hy

end Packet
end DelayedHopf
