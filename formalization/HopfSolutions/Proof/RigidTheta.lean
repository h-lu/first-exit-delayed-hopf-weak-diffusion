module

public import HopfSolutions.Proof.RigidClock
public import HopfSolutions.Proof.LimitShape

/-! The limiting polar product cannot be constant near any regular real point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Rigidity

open Theta
open Complex (I)

variable {a : Data} {τ b z c w : ℂ} {x y p ξ α : ℝ}
variable {f g P Q C T : ℂ → ℂ} {N : ℕ → ℤ} {Z : ℕ → ℂ} {D : ℕ → ℝ}

def duration (P Q : ℂ → ℂ) (w : ℂ) := Geometry.duration (P w) (Q w)

lemma clocked (ha : a.Valid) (e : Entire P Q C) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h₁ : P x = A) (h₂ : Q x = B) (h₃ : C x ≠ 0) :
    Clocked a P Q C (duration P Q) x := by
  have hd : Geometry.Domain a (P x) (Q x) := by rw [h₁,h₂]; exact Geometry.domain_real ha hA hB
  have hn := Complex.slitPlane_ne_zero hd.2.1
  refine ⟨⟨Complex.slitPlane_ne_zero hd.1,hn,h₃⟩,?_,hd.2.2.2, A,B,hA,hB,h₁,h₂,?_⟩
  · have hr : AnalyticAt ℂ (fun w => Geometry.rel (P w) (Q w)) x :=
      ((e.left.analyticAt _).sub (e.right.analyticAt _)).div (e.right.analyticAt _) hn
    exact ((Geometry.ψ_analytic hd.2.2.1).comp
      (f := fun w => Geometry.rel (P w) (Q w)) hr).div (e.right.analyticAt _) hn
  · rw [duration,h₁,h₂,Geometry.duration_eq hA hB]

def factor (a : Data) (χ t : ℝ) (u : ℂ) :=
  Complex.exp (-I * ((a.p + χ) * a.M * t : ℝ)) *
    (u / (‖u‖ : ℂ)) * Complex.exp (-I * χ * Real.log ‖u‖)

def time (a : Data) (u v : ℂ) := Carrier.inv a (blowup (‖u‖^2) (‖v‖^2))

def duo (a : Data) (u v : ℂ) :=
  factor a 0 (time a u v) u * factor a 0 (time a u v) v

lemma phase_sq (ha : a.Valid) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h₁ : P x = A) (h₂ : Q x = B) :
    Complex.exp (-I * (a.p * a.M * Carrier.inv a (blowup A B) : ℝ)) ^ 4 =
      phaseTerm a (duration P Q) x := by
  rw [phaseTerm,duration,h₁,h₂,Geometry.duration_eq hA hB,← Complex.exp_nat_mul]
  congr 1
  have ht := Clock.positive hA.le hB.le (add_pos hA hB)
  have hm := Complex.ofReal_ne_zero.mpr ha.M_pos.ne'
  rw [Carrier.inv,coeff]
  push_cast
  rw [Complex.ofReal_log ((mul_pos (mul_pos zero_lt_two ha.M_pos) ht).le)]
  push_cast
  field_simp
  ring

lemma duo_fixed (ha : a.Valid) {u v : ℂ} (hu : 0 < ‖u‖^2) (hv : 0 < ‖v‖^2)
    (h₁ : P x = (‖u‖^2:ℝ)) (h₂ : Q x = (‖v‖^2:ℝ)) (h₃ : C x = u*v)
    (he : duo a u v = c) : Fixed a P Q C (duration P Q) (c^2) x := by
  unfold Fixed
  rw [h₃,← phase_sq ha hu hv h₁ h₂,h₁,h₂,← he]
  have hne₁ := Complex.ofReal_ne_zero.mpr (show ‖u‖ ≠ 0 from fun h => by simp [h] at hu)
  have hne₂ := Complex.ofReal_ne_zero.mpr (show ‖v‖ ≠ 0 from fun h => by simp [h] at hv)
  simp only [duo,factor,time,add_zero,Complex.ofReal_zero,mul_zero,zero_mul,
    Complex.exp_zero,mul_one,Complex.ofReal_pow]
  field_simp


theorem theta_nonconstant (ha : a.Valid) (hf : Law τ b f) (x : ℝ) (c : ℂ) :
    ¬ ∀ᶠ y : ℝ in 𝓝 x, 0 < ‖f y‖^2 ∧ 0 < ‖f (-y)‖^2 ∧ duo a (f y) (f (-y)) = c := by
  intro he
  have hp := power_diff hf.diff
  have e : Entire (power f) (flip (power f)) (pair f) :=
    ⟨hp,flip_diff hp,pair_diff hf.diff⟩
  have hq (y : ℝ) : flip (power f) y = ((‖f (-y)‖^2:ℝ):ℂ) := by
    rw [flip,← Complex.ofReal_neg,power_real]
  apply not_fixed (T := duration (power f) (flip (power f))) (c := c^2) ha e (x := x)
  · filter_upwards [he] with y hy
    have hn : f y ≠ 0 := by intro h; simp [h] at hy
    have hm : f (-y) ≠ 0 := by intro h; simp [h] at hy
    exact ⟨clocked ha e hy.1 hy.2.1 (power_real f y) (hq y) (mul_ne_zero hn hm),
      returns hf hn hm⟩
  filter_upwards [he] with y hy
  exact duo_fixed ha hy.1 hy.2.1 (power_real f y) (hq y) rfl hy.2.2

theorem nonconstant (ha : a.Valid) (x : ℝ) (c : ℂ) :
    ¬ ∀ᶠ y : ℝ in 𝓝 x,
      0 < ‖Packet.wave a ξ α y‖^2 ∧ 0 < ‖Packet.wave a ξ α (-y)‖^2 ∧
      duo a (Packet.wave a ξ α y) (Packet.wave a ξ α (-y)) = c := by
  intro h
  have hp := mul_pos zero_lt_two Real.pi_pos
  have hm : Tendsto (fun y => y * (2*π)) (𝓝 (x/(2*π))) (𝓝 x) := by
    simpa [div_mul_cancel₀ _ hp.ne'] using
      (tendsto_id : Tendsto (fun y => y) (𝓝 (x/(2*π))) (𝓝 (x/(2*π)))).mul_const (2*π)
  apply theta_nonconstant ha (Packet.law ha ξ α) (x/(2*π)) c
  filter_upwards [hm.eventually h] with y hy
  have hn : (2:ℂ) * π ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  simpa only [Packet.wave,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_div_cancel_right₀ _ hn,
    neg_div] using hy

end Rigidity
end DelayedHopf
