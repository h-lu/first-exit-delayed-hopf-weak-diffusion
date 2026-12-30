module

public import HopfSolutions.Proof.ShiftRaw

/-! Normalization by the fractional power of the scale. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Shift

open Tracks Spectral Passage Growth Dependence Recenter
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

variable {Y Z : ℝ → Jet} {T : ℝ} {π₀ : Channel → ℤ → ℂ}

open Fast
variable {G₁ : Fast.System} {k₁ : ℕ}
variable {Φ : ℂ → ℝ → Jet}

def scale (η : ℝ) : ℂ := ((η^(8/3:ℝ) : ℝ) : ℂ)⁻¹

lemma scale_norm (he : 0 < η) : ‖scale η‖ = (η^(8/3:ℝ))⁻¹ := by
  rw [scale,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_pos_of_pos he _).le]

lemma pair_mul (m : ℕ) (r : ℝ) (c : ℂ) (P : Jet) :
    pair m r (c • P) = ‖c‖*pair m r P := by
  simp only [pair,Pi.smul_apply,pnorm_scale,mul_max_of_nonneg _ _ (norm_nonneg c)]

lemma comm_mul (hw : ξ ∈ S) (ho : IsOpen S) (hu : Hol S U) (c : ℂ) :
    comm (fun w => c • U w) ξ = c • comm U ξ := by
  have h₁ : dz (fun w => c • U w) ξ = c • dz U ξ := by
    funext i n d
    exact ((hu.at_point ho hw i n d).const_mul c).deriv
  have h₂ : dy (c • U ξ) = c • dy (U ξ) := by
    funext i n d
    simp [dy,gradient,mul_left_comm]
  rw [comm,h₁,h₂,comm,smul_sub]

def remainderCost (a : Data) (b : Setup) (B M K η : ℝ) :=
  ‖scale η‖*(5*totalError a b B M K η)

lemma remainder_rapid (ha : a.Valid) (hb : 1 < b.Cstar) (hB : 0 < B)
    (hm : 0 ≤ M) (hk : 0 ≤ K) : Rapid (remainderCost a b B M K) := by
  have ht := (rapid_total ha hb hB hm hk).mul (by norm_num : (0:ℝ) ≤ 5)
  intro d
  filter_upwards [eta_small,ht (d+3)] with η he hh
  rw [remainderCost,scale_norm he.1,inv_mul_le_iff₀ (Real.rpow_pos_of_pos he.1 _),mul_comm _ (η^d)]
  apply hh.trans
  rw [pow_add,← Real.rpow_natCast (x := η) (n := 3)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge he.1 he.2.1
    (by norm_num)) (pow_nonneg he.1.le _)

def scaled (η : ℝ) (U : ℂ → Jet) (Φ : ℂ → ℝ → Jet) (ξ : ℂ) :=
  scale η • jump U Φ ξ

lemma scaled_zero (η U Φ ξ i) :
    scaled η U Φ ξ i 0 = mismatch η (U ξ) (Φ ξ 0) i := by
  funext d
  simp [scaled,scale,jump,Fast.mismatch,div_eq_mul_inv,mul_comm]

lemma scale_estimate (hw : ξ ∈ S) (ho : IsOpen S) (hu : Hol S (jump U Φ))
    (hp : Mass m r (5*(B+K*(A*pair m r (jump U Φ ξ)))) (comm (jump U Φ) ξ)) (η : ℝ) :
    Mass m r (5*A*K*pair m r (scaled η U Φ ξ)+‖scale η‖*(5*B))
      (comm (scaled η U Φ) ξ) := by
  unfold scaled
  rw [comm_mul hw ho hu,pair_mul]
  exact (hp.smul _).le (le_of_eq (by ring))

end Shift
end DelayedHopf
