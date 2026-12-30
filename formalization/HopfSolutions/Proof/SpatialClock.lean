module

public import HopfSolutions.Proof.GermDeriv
public import HopfSolutions.Proof.LimitShape
public import HopfSolutions.Proof.Singularity

/-! The spatial complex clock for an entire input with the reflected second band. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Geometry

open Theta

def regular (a : Data) (f : ℂ → ℂ) (z : ℂ) : Prop := Domain a (power f z) (power f (-z))
def atPoint (a : Data) (f : ℂ → ℂ) (z : ℂ) := instant a (power f z) (power f (-z))
def patch (a : Data) (f : ℂ → ℂ) (t : ℝ) (z : ℂ) := -(t:ℂ) + atPoint a f z

variable {a : Data} {f : ℂ → ℂ} {z : ℂ} {x ξ α η t : ℝ}

lemma regular_real (ha : a.Valid) (hf : 0 < ‖f x‖^2) (hg : 0 < ‖f (-x)‖^2) :
    regular a f x := by
  rw [regular,power_real,← Complex.ofReal_neg,power_real,Complex.ofReal_neg]
  exact domain_real ha hf hg

lemma by_real (ha : a.Valid) (h : regular a f x) :
    0 < ‖f x‖^2 ∧ 0 < ‖f (-x)‖^2 ∧
      atPoint a f x = (Carrier.inv a (blowup (‖f x‖^2) (‖f (-x)‖^2)) : ℂ) := by
  have h1 := Complex.slitPlane_ne_zero h.1
  have h2 := Complex.slitPlane_ne_zero h.2.1
  rw [power_real] at h1
  rw [← Complex.ofReal_neg,power_real,Complex.ofReal_neg] at h2
  have hp := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (Complex.ofReal_ne_zero.mp h1))
  have hq := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (Complex.ofReal_ne_zero.mp h2))
  refine ⟨hp,hq,?_⟩
  rw [atPoint,power_real,← Complex.ofReal_neg,power_real,Complex.ofReal_neg]
  exact instant_eq ha hp hq

lemma regular_analytic (hf : Differentiable ℂ f) (h : regular a f z) (t : ℝ) :
    AnalyticAt ℂ (patch a f t) z := by
  have hp := power_diff hf
  have hq : Differentiable ℂ (fun z => power f (-z)) := hp.comp differentiable_id.neg
  exact analyticAt_const.add (h.analytic (q := fun z => power f (-z)) (z := z)
    (hp.analyticAt z) (hq.analyticAt z))

lemma regular_event (hf : Differentiable ℂ f) (h : regular a f z) :
    ∀ᶠ w in 𝓝 z, regular a f w := by
  have hp := (power_diff hf).continuous
  exact (h.limit (hp.tendsto z) ((hp.tendsto (-z)).comp (continuousAt_id.neg.tendsto))).1

lemma gap_eq (ha : a.Valid) (he : 0 < η) (h : regular a (Packet.series a η) x) :
    arrival a η x ≠ ⊤ ∧ patch a (Packet.series a η) (tStar a η) x = (gap a η x : ℂ) := by
  obtain ⟨h1,h2,h3⟩ := by_real ha h
  have hs : ‖Cwave a η .plus x‖^2 + ‖Cwave a η .minus x‖^2 ≠ 0 := by
    rw [Packet.norm_plus ha he,Packet.norm_minus ha he]
    exact (add_pos h1 h2).ne'
  refine ⟨by simp [arrival,hs],?_⟩
  rw [patch,h3,gap,Slit.tx_def hs,Packet.norm_plus ha he,Packet.norm_minus ha he,
    Complex.ofReal_sub]
  ring

lemma nonflat_limit (ha : a.Valid) (h : regular a (Packet.wave a ξ α) x) (t : ℝ) :
    ∃ n : ℕ, 0 < n ∧ iteratedDeriv n (patch a (Packet.wave a ξ α) t) x ≠ 0 := by
  have hf := Packet.wave_diff ha ξ α
  apply nonflat (regular_analytic hf h t)
  intro hc
  let f := Packet.wave a ξ α
  apply Packet.nonconstant (ξ := ξ) (α := α) ha x (blowup (‖f x‖^2) (‖f (-x)‖^2))
  have he := Complex.continuous_ofReal.continuousAt.tendsto.eventually
    (hc.and (regular_event hf h))
  filter_upwards [he] with y hy
  obtain ⟨hp,hq,ht⟩ := by_real ha hy.2
  obtain ⟨hp',hq',ht'⟩ := by_real ha h
  have hh := hy.1
  rw [patch,patch,ht,ht',add_right_inj] at hh
  have ht'' := congrArg (Carrier.r a) (Complex.ofReal_injective hh)
  rw [Carrier.r_inv ha (Clock.positive hp.le hq.le (add_pos hp hq)),
    Carrier.r_inv ha (Clock.positive hp'.le hq'.le (add_pos hp' hq'))] at ht''
  exact ⟨hp,hq,ht''⟩

end Geometry
end DelayedHopf
