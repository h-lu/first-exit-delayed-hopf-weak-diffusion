module

public import HopfSolutions.Proof.SendLog

/-! A pointwise refinement of the upper model at displacement zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample} {ζ : ι → ℂ} {q : Bool}

open Branch Hyperbolic Taylor
variable {θ R₀ B₀ : ℝ}

def sharpCost (a : Data) (χ₀ K B C H L : ℝ) :=
  diagBound a χ₀ K * (2*((1+χ₀)*(8*H)+Branch.fee a χ₀ K B C)+L)

lemma fee_pos (a : Data) (hc : 0 < χ₀) (hk : 0 < K) (hB : 0 < B) (hC : 0 < C) :
    0 < Branch.fee a χ₀ K B C := by
  have := cube_pos (by norm_num : 0 < (4:ℝ))
  unfold Branch.fee; positivity

lemma sharp_pos (a : Data) (hc : 0 < χ₀) (hk : 0 < K) (hB : 0 < B) (hC : 0 < C)
    (hH : 0 < H) (hl : 0 < L) : 0 < sharpCost a χ₀ K B C H L := by
  have := diagBound_pos a χ₀ hk
  have := fee_pos a hc hk hB hC
  unfold sharpCost; positivity

lemma sharp_model (h : Tip a η χ χ₀ K R₀ B C H δ θ r R A W X (shiftedGap a η χ X t) t)
    (hR : 0 ≤ R) (hc : 0 < χ₀) (hl : 0 < L) (hv : ∀ i j, ‖v i j‖ ≤ L) (i j) :
    ‖upperModel a η χ W v X t i j - diagonal a η χ X (shiftedGap a η χ X t) i j‖ ≤
      sharpCost a χ₀ K B C H L / Real.sqrt r * (cube r + logPrice η r) := by
  have hy : |(0:ℝ)| ≤ R := by rwa [abs_zero]
  have h₁ := h.base_eq hy i j
  have h₂ := (h.leading i j).real_le hy
  simp only [Branch.base,diag,gapShift,AddCircle.coe_zero,add_zero] at h₁ h₂
  have h₃ := (Complex.norm_exp_sub_one_le (((h.advanced i j).real_le hy).trans h.budget)).trans
    (mul_le_mul_of_nonneg_left (advance_le h hR i j) zero_le_two)
  have hr := h.sector.pos
  have he := h.ep
  have hp := (div_pos he hr).le.trans (price_le he h.er)
  have hF := fee_pos a hc h.inputs.cap h.small.log h.small.cf
  have hD := diagBound_pos a χ₀ h.inputs.cap
  have hH := (abs_nonneg _).trans h.gamma
  have hw := cube_pos hr
  let d := diagonal a η χ X (shiftedGap a η χ X t) i j
  simp only [upperModel,h₁]
  rw [show d * Complex.exp (advance a η χ X t i j 0) +
      (η:ℂ)/shiftedGap a η χ X t * d * v i j - d =
      d*((Complex.exp (advance a η χ X t i j 0)-1) + (η:ℂ)/shiftedGap a η χ X t*v i j) by ring,
      norm_mul]
  apply (mul_le_mul h₂ (norm_add_le ..) (norm_nonneg _) (by positivity)).trans
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg he.le,h.sector.norm]
  have hx := mul_le_mul (price_le he h.er) (hv i j) (norm_nonneg _) hp
  apply (mul_le_mul_of_nonneg_left (add_le_add h₃ hx) (by positivity)).trans
  rw [sharpCost,mul_div_right_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold scalarCost
  linarith only [mul_nonneg hF.le hp,mul_nonneg hl.le hw.le,
    mul_nonneg (show 0 ≤ (1+χ₀)*(8*H) by positivity) hw.le]

end Emission
end DelayedHopf
