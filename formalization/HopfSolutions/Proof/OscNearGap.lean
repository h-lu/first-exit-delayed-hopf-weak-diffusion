module

public import HopfSolutions.Proof.OscClock

/-! Comparison of the local upper amplitude at nearby real points. -/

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

lemma upper (hq : Factor.Maximum a b η χ u₀ .mixed)
    (hx : X ∈ sublevel a η b.g₀) :
    ‖(signal a b η χ u₀ X).1‖ ≤ localUpper a b η χ u₀ X := by
  have hh := hq.2 (show Real.exp (-a.p*gap a η X/η) * amplitude a b η χ u₀ .mixed X ∈
    weightedValues a b η χ u₀ .mixed from ⟨X,hx,rfl⟩)
  rw [localUpper]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
  simp only [amplitude,← mul_assoc,← Real.exp_add]
  rw [show -b.Kstar+a.p*gap a η X/η+(-a.p*gap a η X/η+b.Kstar)=0 by ring,Real.exp_zero,one_mul]

lemma compare_upper (ha : a.Valid) (he : 0 < η) (hq : Factor.Maximum a b η χ u₀ .mixed)
    (hy : Y ∈ sublevel a η b.g₀) (hh : gap a η Y-gap a η X ≤ C*η)
    (hn : 0 ≤ qStar a b η χ u₀ .mixed) :
    ‖(signal a b η χ u₀ Y).1‖ ≤ Real.exp (a.p*C)*localUpper a b η χ u₀ X := by
  apply (upper hq hy).trans
  rw [localUpper,localUpper,← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ hn
  rw [Real.exp_le_exp]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hh ha.p_pos.le]

lemma upper_floor (ha : a.Valid) (he : η ∈ Ioc 0 1) (hh : 0 ≤ gap a η X) (hk : 0 < k)
    (hq : k*η^((d:ℝ)/2) ≤ qStar a b η χ u₀ .mixed) :
    Real.exp (-b.Kstar)*k*η^d ≤ localUpper a b η χ u₀ X := by
  have hp := ha.p_pos
  have hη := he.1
  rw [localUpper,mul_assoc]
  apply mul_le_mul _ _ (by positivity) (Real.exp_pos _).le
  · exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  apply le_trans _ hq
  rw [← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge he.1 he.2
    (by linarith [Nat.cast_nonneg (α := ℝ) d])) hk.le


namespace Geometry
variable (geo : Geometry a b η C₀ H R)
include geo

lemma local_change (hx : X ∈ sublevel a η (C₀*η*DelayedHopf.L η)) (hy : |y| ≤ nearRadius η) :
    X+(y:Space) ∈ sublevel a η b.g₀ ∧
      |gap a η (X+(y:Space))-gap a η X| ≤ increment C₀ H*η := by
  obtain ⟨t,ht,hp⟩ := geo.plane hx
  have hu := hy.trans geo.radius_le
  obtain ⟨hh,hb⟩ := hp y hu
  have he := geo.small.1
  have h₀ : |t*y| ≤ C₀*η+H*η := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans
    rw [nearRadius,← mul_div_assoc,div_le_iff₀ geo.log_pos]
    linarith only [ht,le_mul_of_one_le_right (mul_pos geo.curve he).le geo.log]
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu 2) geo.curve.le
  rw [Real.sq_sqrt he.le] at h₁
  have h₂ : |gap a η (X+(y:Space))-gap a η X| ≤ increment C₀ H*η := by
    unfold increment
    exact (abs_sub_le _ (gap a η X + t*y) _).trans (by
      rw [add_sub_cancel_left,← sub_sub]
      linarith only [hb,h₀,h₁])
  refine ⟨(Clock.sublevel_iff ..).mpr ⟨hh,?_⟩,h₂⟩
  linarith only [(abs_le.mp h₂).2,((Clock.sublevel_iff ..).mp hx).2,geo.cut]

lemma sqrt_change (hx : X ∈ sublevel a η (C₀*η*DelayedHopf.L η)) :
    |gap a η (X+(√η:ℝ))-gap a η X| ≤ increment C₀ H*η*DelayedHopf.L η := by
  obtain ⟨t,ht,hp⟩ := geo.plane hx
  have hh := (hp (√η) (abs_of_nonneg (Real.sqrt_nonneg _)).le).2
  have hu := abs_sub_le (gap a η (X+(√η:ℝ))) (gap a η X+t*√η) (gap a η X)
  rw [add_sub_cancel_left,← sub_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hu
  rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt geo.small.1.le] at hh
  unfold increment
  linarith only [hh,hu,ht,le_mul_of_one_le_right (mul_pos geo.curve geo.small.1).le geo.log]
end Geometry

end Oscillation
end DelayedHopf
