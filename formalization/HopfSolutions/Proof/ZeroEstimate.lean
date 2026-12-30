module

public import HopfSolutions.Proof.ZeroWeighted

/-! Endpoint control uniform over the turning point and for incoming lines. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ZeroMode

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

namespace Scalar
open Radial
variable {D : ℝ} {Z : ℝ → ℂ} {l : ℝ → ℝ}

def cost (χ₀ K M B : ℝ) := (B+16*M)*Real.exp (2*(K*18+χ₀*4))

lemma cost_nn (χ₀ K : ℝ) (hm : 0 ≤ M) (hb : 0 ≤ B) : 0 ≤ cost χ₀ K M B := by
  unfold cost; positivity

namespace Inequality
variable (h : Inequality η χ χ₀ K M c Z l (Icc x y))
include h

lemma estimate (hxy : x ≤ y) (hb : 0 ≤ B) (hx : l x ≤ B*η)
    (hδ : 0 < δ) (hl : ∀ s ∈ Icc x y, δ ≤ ‖Z s‖) :
    l y*power ‖Z y‖ ≤ cost χ₀ K M B*η*scale3 δ := by
  have hd (s) (hs : s ∈ Icc x y) := h.deriv s hs
  have h₁ := left_mem_Icc.mpr hxy
  have h₂ := right_mem_Icc.mpr hxy
  have hc : ContinuousOn (weighted η M δ c Z l) (Icc x y) := by
    refine (h.cont.mul ?_).add (continuousOn_const.mul ?_)
    · exact fun s hs => (power_D (hd s hs) (h.range s hs).rp).continuousAt.continuousWithinAt
    intro s hs
    obtain ⟨_,ha,_⟩ := allowance_D (hd s hs) h.lower hδ (hl s hs)
    exact ha.continuousAt.continuousWithinAt
  have hh := integrate hxy hc (fun s hs => h.step hs hδ (hl s hs))
  have he := (h.range x h₁).ep
  have hg := mul_nonneg h.fee he.le
  have ha := allowance_bounds h.cap hδ (hl x h₁)
  have hv := (abs_nonneg _).trans h.phase
  have hp : clock K χ₀ η c (Z y) - clock K χ₀ η c (Z x) ≤ 2*(K*18+χ₀*4) := by
    linarith only [(abs_le.mp (clock_abs (h.range x h₁) h.cap h.rate hv)).1,
      (abs_le.mp (clock_abs (h.range y h₂) h.cap h.rate hv)).2]
  have hy : l y*power ‖Z y‖ ≤ weighted η M δ c Z l y :=
    le_add_of_nonneg_right (mul_nonneg hg (allowance_bounds h.cap hδ (hl y h₂)).1)
  have hu : weighted η M δ c Z l x ≤ (B+16*M)*η*scale3 δ := by
    have hs := scale_ge hδ ((hl x h₁).trans (h.range x h₁).cap)
    exact (add_le_add (mul_le_mul hx ((power_cap (h.range x h₁)).trans hs)
      (power_pos (h.range x h₁).rp).le (mul_nonneg hb he.le))
      (mul_le_mul_of_nonneg_left ha.2 hg)).trans_eq (by ring)
  have hn : 0 ≤ weighted η M δ c Z l x :=
    add_nonneg (mul_nonneg (h.nn x h₁) (power_pos (h.range x h₁).rp).le) (mul_nonneg hg ha.1)
  exact ((hy.trans hh).trans (mul_le_mul hu (Real.exp_le_exp.mpr hp)
    (Real.exp_pos _).le (hn.trans hu))).trans_eq (by unfold cost; ring)
end Inequality

lemma power_div (he : 0 < η) (hr : 0 < r) : power (η/r) = power η / power r :=
  Real.div_rpow he.le hr.le _

lemma power_ge (hr : Range η r) : η/r ≤ power (η/r) := by
  have hh := scale_ge (div_pos hr.ep hr.rp) ((div_le_one hr.rp).mpr hr.small)
  exact (one_le_div (div_pos hr.ep hr.rp)).mp hh

namespace Inequality
variable (h : Inequality η χ χ₀ K M c Z l (Icc x y))
include h

lemma all_lines (hxy : x ≤ y) (hb : 0 ≤ B) (hx : l x ≤ B*η) :
    l y ≤ cost χ₀ K M B*power (η/‖Z y‖) := by
  have hh := h.range y (right_mem_Icc.mpr hxy)
  rw [power_div hh.ep hh.rp,← mul_div_assoc,le_div_iff₀ (power_pos hh.rp)]
  apply (h.estimate hxy hb hx hh.ep (fun s hs => (h.range s hs).small)).trans_eq
  rw [mul_assoc,mul_comm η,scale_power hh.ep]

lemma incoming (hxy : x ≤ y) (hb : 0 ≤ B) (hx : l x ≤ B*η)
    (hl : ∀ s ∈ Icc x y, ‖Z y‖ ≤ ‖Z s‖) :
    l y ≤ cost χ₀ K M B*η/‖Z y‖ := by
  have hh := h.range y (right_mem_Icc.mpr hxy)
  apply (mul_le_mul_iff_left₀ (power_pos hh.rp)).mp
  exact (h.estimate hxy hb hx hh.rp hl).trans_eq (by unfold scale3; ring)

end Inequality
end Scalar

end ZeroMode
end DelayedHopf
