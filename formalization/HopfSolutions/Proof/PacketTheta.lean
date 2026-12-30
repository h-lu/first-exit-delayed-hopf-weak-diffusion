module

public import HopfSolutions.Proof.PacketAmplitude
public import HopfSolutions.Proof.ThetaSimple

/-! Identification of the limiting packet with Mathlib's two-variable Jacobi theta function. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Packet

open Complex (I)

variable {a : Data} {ξ α : ℝ}

def τ (a : Data) : ℂ := ((-4*a.p*a.D/π:ℝ):ℂ) + ((q a / (2*π):ℝ):ℂ) * I
def b (a : Data) (ξ α : ℝ) := ((α:ℂ) - q a * ξ * I) / (2*π)
def unitWave (a : Data) (ξ α : ℝ) (z : ℂ) :=
  (W a ξ:ℂ) * jacobiTheta₂ (z + b a ξ α) (τ a)
def wave (a : Data) (ξ α : ℝ) (z : ℂ) := unitWave a ξ α (z/(2*π))

lemma τ_pos (ha : a.Valid) : 0 < (τ a).im := by
  simp only [τ,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_im,Complex.I_re,
    Complex.ofReal_re,zero_mul,zero_add,add_zero,mul_one]
  exact div_pos (q_pos ha) (by positivity)

lemma term (a : Data) (ξ α : ℝ) (m : ℤ) (z : ℂ) :
    mode a ξ α m * osc m z =
    W a ξ * jacobiTheta₂_term m (z/(2*π) + b a ξ α) (τ a) := by
  rw [mode,amp,Complex.ofReal_mul,Complex.ofReal_exp,osc,jacobiTheta₂_term,
    mul_assoc,mul_assoc,← Complex.exp_add,← Complex.exp_add]
  congr 2
  unfold exponent b τ
  push_cast
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma limit_sum (ha : a.Valid) (ξ α : ℝ) (z : ℂ) :
    HasSum (fun m => mode a ξ α m * osc m z) (wave a ξ α z) := by
  simp only [term]
  exact (hasSum_jacobiTheta₂_term _ (τ_pos ha)).mul_left _

lemma law (ha : a.Valid) (ξ α : ℝ) :
    Theta.Law (τ a) (b a ξ α) (unitWave a ξ α) := by
  have h := Theta.theta_law (τ_pos ha) (b a ξ α)
  refine ⟨h.diff.const_mul _,?_,?_⟩
  · intro z
    rw [unitWave,unitWave,add_right_comm,jacobiTheta₂_add_left]
  intro z
  rw [unitWave,unitWave,add_right_comm,jacobiTheta₂_add_left',Theta.mult,mul_left_comm]

lemma zero (a : Data) (ξ α : ℝ) : ∃ z, unitWave a ξ α z = 0 := by
  exact ⟨(τ a+1)/2 - b a ξ α,by rw [unitWave,sub_add_cancel,Theta.half_period_zero,mul_zero]⟩

lemma wave_diff (ha : a.Valid) (ξ α : ℝ) : Differentiable ℂ (wave a ξ α) :=
  (law ha ξ α).diff.comp (differentiable_id.div_const _)

end Packet
end DelayedHopf
