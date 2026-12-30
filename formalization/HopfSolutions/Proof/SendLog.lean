module

public import HopfSolutions.Proof.SendSystem

/-! Pointwise control of the logarithmic time shift with the full ratio of the two scales. -/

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

def logPrice (η r : ℝ) := (1+Real.log (r/η)) * (η/r)

lemma price_le (he : 0 < η) (hr : η ≤ r) : η/r ≤ logPrice η r :=
  le_mul_of_one_le_left (div_nonneg he.le (he.trans_le hr).le)
    (le_add_of_nonneg_right (Real.log_nonneg ((one_le_div he).mpr hr)))

lemma sharp_log (h : Cone a r z) (he : 0 < η) (hr : η ≤ r) :
    ‖Complex.log z - Real.log η‖ ≤ 4*(1+Real.log (r/η)) := by
  have hn := Real.log_nonneg ((one_le_div he).mpr hr)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.log_re,h.norm,Complex.ofReal_re,
    ← Real.log_div h.pos.ne' he.ne',abs_of_nonneg hn,Complex.sub_im,Complex.ofReal_im,
    sub_zero,Complex.log_im]
  linarith only [hn,Complex.abs_arg_le_pi z,Real.pi_lt_four]

lemma sharp_shift (h : Cone a r z) (he : 0 < η) (hr : η ≤ r) (hg : |gammaShift a χ| ≤ H)
    (hm : 8*H*Real.sqrt (η/r) ≤ a.p/16) :
    ‖logShift a η χ z‖ ≤ 8*H*logPrice η r := by
  have hp := h.pos
  have hs := shifted_small h he hr hg hm (v := z)
    (by rw [sub_self,norm_zero]; have := h.valid.p_pos; positivity)
  have hx := Real.log_nonneg ((one_le_div he).mpr hr)
  have hH := (abs_nonneg _).trans hg
  apply (h.log_diff hs).trans
  rw [shiftedD,add_sub_cancel_left,norm_mul,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos he]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hg he.le) (sharp_log h he hr) (norm_nonneg _)
      (by positivity)) (by positivity : 0 ≤ 2/r))
  unfold logPrice
  exact le_of_eq (by ring)

def scalarCost (a : Data) (χ₀ K B C H η r : ℝ) :=
  (1+χ₀)*(8*H*logPrice η r) + Branch.fee a χ₀ K B C*cube r

lemma advance_le (h : Tip a η χ χ₀ K R₀ B C H δ θ r R A W X (shiftedGap a η χ X t) t)
    (hR : 0 ≤ R) (i : Channel) (j : Side) :
    ‖advance a η χ X t i j 0‖ ≤ scalarCost a χ₀ K B C H η r := by
  have hy : |(0:ℝ)| ≤ R := by rwa [abs_zero]
  have he := (h.small.excess_disk h.inputs h.phase h.span h.sector h.leads i j).real_le hy
  rw [advance]
  apply (norm_add_le ..).trans
  apply add_le_add _ he
  rw [norm_mul,neg_div,norm_neg,Branch.beta_signed,gapShift,AddCircle.coe_zero,add_zero]
  exact mul_le_mul (Sector.norm_beta h.phase i) (sharp_shift h.sector h.ep h.er h.gamma h.margin)
    (norm_nonneg _) (by have := (abs_nonneg _).trans h.phase; positivity)

end Emission
end DelayedHopf
