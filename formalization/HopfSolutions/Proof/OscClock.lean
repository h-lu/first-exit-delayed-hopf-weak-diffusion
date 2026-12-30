module

public import HopfSolutions.Proof.OscAway
public import HopfSolutions.Proof.FactorFloor

/-! Real clock variation on the logarithmically reduced square-root scale. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Oscillation

open Tracks Spectral Passage Growth Dependence Shift
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j l₀ : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

open Metric
variable {ρ ν θ h G₁ τ : ℝ}

variable {C₀ G₀ C₁ C₂ u v₁ : ℝ} {u₀ : Trajectory} {Y : Space}

def nearRadius (η : ℝ) := Real.sqrt η / DelayedHopf.L η
def nearRate (η : ℝ) := η^(3/4:ℝ) * DelayedHopf.L η
def increment (C₀ H : ℝ) := C₀ + 2*H

lemma step_rate (he : 0 < η) :
    nearRate η = η^(1/4:ℝ)*(Real.sqrt η * DelayedHopf.L η) := by
  rw [nearRate,← mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_add he]
  norm_num

structure Geometry (a : Data) (b : Setup) (η C₀ H R : ℝ) : Prop where
  valid : a.Valid
  positive : 0 < b.g₀
  small : η ∈ Ioc 0 1
  log : 1 ≤ DelayedHopf.L η
  rate : Real.sqrt η * DelayedHopf.L η ≤ 1
  height : 0 ≤ C₀
  curve : 0 < H
  reach : Real.sqrt η < R
  cut : C₀*η*DelayedHopf.L η + increment C₀ H*η ≤ b.g₀
  least : IsLeast (times a η) (tStar a η)
  planes : ∀ x : ℝ, (x:Space) ∈ sublevel a η (3*b.g₀) → ∃ t, Factor.Plane a η x R H t

lemma geometry (ha : a.Valid) (hl : Lattice a b.g₀) (hc : 0 ≤ C₀) :
    ∃ H R : ℝ, 0 < H ∧ 0 < R ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), Geometry a b η C₀ H R := by
  obtain ⟨R,H,hr,hh,hp⟩ := Factor.planes hl
  obtain ⟨_,_,hm⟩ := hl.2.1
  have ht : Tendsto (fun η => C₀*(η*DelayedHopf.L η)+increment C₀ H*η) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_eta_L.const_mul C₀).add (eta_tendsto.const_mul (increment C₀ H))
  refine ⟨H,R,hh,hr,?_⟩
  filter_upwards [hm,hp,eta_small,Fast.sqrt_zero.eventually_lt_const hr,
    Fast.sqrt_time.eventually_le_const zero_lt_one,ht.eventually_le_const hl.1]
      with η h₁ h₂ he h₃ h₄ h₅
  refine ⟨ha,hl.1,⟨he.1,he.2.1⟩,he.2.2.1,?_,hc,hh,h₃,by rwa [mul_assoc C₀],h₁.2.1,h₂⟩
  exact (mul_le_mul_of_nonneg_left (show DelayedHopf.L η ≤ Fast.terminal η+1 by
    unfold Fast.terminal; nlinarith [sq_nonneg (DelayedHopf.L η-1)]) (Real.sqrt_nonneg η)).trans h₄

namespace Geometry
variable (geo : Geometry a b η C₀ H R)
include geo

lemma log_pos : 0 < DelayedHopf.L η := zero_lt_one.trans_le geo.log
lemma inc : 0 < increment C₀ H := add_pos_of_nonneg_of_pos geo.height (mul_pos (by norm_num) geo.curve)
lemma inner : C₀*η*DelayedHopf.L η ≤ b.g₀ :=
  (le_add_of_nonneg_right (mul_pos geo.inc geo.small.1).le).trans geo.cut
lemma radius_pos : 0 < nearRadius η := div_pos (Real.sqrt_pos.mpr geo.small.1) geo.log_pos
lemma radius_le : nearRadius η ≤ √η := div_le_self (Real.sqrt_nonneg _) geo.log
lemma rate_mem : nearRate η ∈ Icc η (η^(1/4:ℝ)) := by
  constructor
  · unfold nearRate
    have he := geo.small
    exact (show η ≤ η^(3/4:ℝ) by simpa using Real.rpow_le_rpow_of_exponent_ge he.1 he.2 (by norm_num : (3/4:ℝ) ≤ 1)).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg he.1.le _) geo.log)
  rw [step_rate geo.small.1]
  exact mul_le_of_le_one_right (Real.rpow_nonneg geo.small.1.le _) geo.rate

lemma plane (hx : X ∈ sublevel a η (C₀*η*DelayedHopf.L η)) :
    ∃ t, |t| * √η ≤ C₀*η*DelayedHopf.L η + H*η ∧
      ∀ y : ℝ, |y| ≤ √η → arrival a η (X+(y:Space)) ≠ ⊤ ∧
        |gap a η (X+(y:Space))-gap a η X-t*y| ≤ H*|y|^2 := by
  let x := (AddCircle.equivIco (2*π) 0 X).val
  have he : (x:Space) = X := AddCircle.coe_equivIco
  obtain ⟨t,ht⟩ := geo.planes x (by
    rw [he]
    exact Clock.sublevel_mono a η (by linarith only [geo.inner,geo.positive]) hx)
  have h₁ := ht.slope geo.least (Real.sqrt_nonneg _) geo.reach
  rw [Real.sq_sqrt geo.small.1.le,he] at h₁
  refine ⟨t,h₁.trans (add_le_add ((Clock.sublevel_iff ..).mp hx).2 le_rfl),?_⟩
  intro y hy
  have hh := ht.approx (x+y) (by rw [add_sub_cancel_left]; exact hy.trans_lt geo.reach)
  rwa [AddCircle.coe_add,he,add_sub_cancel_left] at hh

end Geometry

end Oscillation
end DelayedHopf
