module

public import HopfSolutions.Proof.RecenterSource

/-! Absorbing the polynomial cost of a spatial derivative into the exponential reserve. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Recenter

open Tracks Spectral Passage Growth Dependence
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

def cost (b : Setup) (η K : ℝ) := (1/2:ℝ)^(bigDegree b η) * ((b.Cstar+2)/η^3) * K

lemma cost_small (hC : degreeFloor B ≤ b.Cstar) (hK : 0 ≤ K) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), cost b η K ≤ Real.exp (-B/η) := by
  filter_upwards [eta_small,Spectral.absorb ((b.Cstar+2)*K) B 3] with η he hh
  have hh' := (degreeFloor_gt B).trans_le hC
  have := he.1
  unfold cost
  rw [show (1/2:ℝ)^(bigDegree b η) * ((b.Cstar+2)/η^3) * K =
    (b.Cstar+2)*K/η^3 * (1/2:ℝ)^(bigDegree b η) by ring]
  exact (mul_le_mul_of_nonneg_left (degree_error hC he.1) (by positivity)).trans hh

lemma degree_loss (h : Room a b η) (hr : b.Rstar*η ≤ r) :
    ((bigDegree b η:ℝ)+1)/r ≤ (b.Cstar+2)/η^2 := by
  have hη := h.ep
  have hr' := (le_mul_of_one_le_left hη.le h.Rgt.le).trans hr
  apply (div_le_div_of_nonneg_left (by positivity) hη hr').trans
  rw [div_le_div_iff₀ hη (sq_pos_of_pos hη)]
  have hc : ((bigDegree b η:ℝ)+1)*η ≤ b.Cstar+2 := by
    linarith only [degree_upper h.Cgt hη h.small.2,h.small.2]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hc hη.le)

lemma degree_loss' (h : Room a b η) (hr : b.Rstar*η ≤ r) :
    ((bigDegree b η:ℝ)+1)/r ≤ (b.Cstar+2)/η^3 :=
  (degree_loss h hr).trans (div_le_div_of_nonneg_left (by linarith [h.Cgt]) (pow_pos h.ep _)
    (pow_le_pow_of_le_one h.ep.le h.small.2 (by norm_num)))

def topCost (a : Data) (χ₀ : ℝ) := 12*(1+χ₀)+2*Fast.forcingCost a

lemma topCost_pos (ha : a.Valid) (hc : 0 ≤ χ₀) : 0 < topCost a χ₀ := by
  have := Fast.forcing_pos ha
  unfold topCost
  positivity

lemma top_cost (h : Room a b η) (hr : b.Rstar*η ≤ r) (hs : r ≤ a.σ/8)
    (hp : Fast.Budget (bigDegree b η) r 1 P) (hξ : ‖ξ‖ ≤ a.σ/4) (hχ : |χ| ≤ χ₀) (X) :
    Fast.Budget (bigDegree b η) (r/2) (cost b η (topCost a χ₀))
      (top a η χ X ξ (bigDegree b η) P) := by
  have he := h.ep
  have hh := h.lower hr
  have hc := (abs_nonneg _).trans hχ
  have hf := Fast.forcing_pos h.valid
  have hC := h.Cgt
  have hd := (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh.le).trans
    (degree_loss h hr)
  apply (top_bound h.valid he hξ hχ ⟨hh,hs⟩ hp X).le
  calc
    _ ≤ 4*(1+χ₀)/η*((1/2:ℝ)^(bigDegree b η)*(3*((b.Cstar+2)/η^2))) +
        (1/2:ℝ)^(bigDegree b η)*((b.Cstar+2)/η^3*(2*1*Fast.forcingCost a)) := by
      have := degree_loss' h hr
      have := h.small.2
      gcongr
    _ = _ := by unfold cost topCost; ring

end Recenter
end DelayedHopf
