module

public import HopfSolutions.Proof.RealSliceTrace

/-! Uniform three-halves order on the real slice, including the vertex. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission.RealAxis

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {t₀ Z : ℝ}

def price (d₀ : UniformData a χ₀ h₀ g₀) (b : Setup) :=
  1 + d₀.K + cost d₀ b / d₀.ρ^(3/2:ℝ)

lemma price_pos (d₀ : UniformData a χ₀ h₀ g₀) (b : Setup) : 0 < price d₀ b := by
  have := d₀.levels.Kpos
  have := d₀.cutoff.pos
  have := cost_pos d₀ b
  unfold price; positivity

lemma power (he : 0 < η) (hs : η ≤ 1) (hr : d₀.ρ ≤ r)
    (hn : Real.exp (-1/η) ≤ η^3) :
    Real.exp (-1/η) + (η^2*d₀.K + Real.sqrt η*(cost d₀ b*η / r^(3/2:ℝ))) ≤
      price d₀ b * η^(3/2:ℝ) := by
  have hd := d₀.cutoff.pos
  have hk := d₀.levels.Kpos
  have hc := cost_pos d₀ b
  have h₁ : η^2 ≤ η^(3/2:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge he hs (by norm_num)
  have h₂ : η^3 ≤ η^2 := pow_le_pow_of_le_one he.le hs (by decide)
  have h₃ : Real.sqrt η*(cost d₀ b*η / r^(3/2:ℝ)) ≤
      cost d₀ b / d₀.ρ^(3/2:ℝ) * η^(3/2:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (mul_pos hc he).le (by positivity) (Real.rpow_le_rpow hd.le hr (by norm_num)))
      (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_eq_rpow,show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add he,Real.rpow_one]
    ring
  unfold price
  linarith only [h₃,hn.trans (h₂.trans h₁),mul_le_mul_of_nonneg_right h₁ hk.le]

lemma estimate (e : Analysis d₀ b B η χ X u₀) (hA : CarrierPair a η χ e.run.A)
    (h : Agreement a b η χ X u₀ e.U) (hn : Real.exp (-1/η) ≤ η^3)
    (hx : x ∈ Icc (frame a b η χ X).left (frame a b η χ X).right) :
    let s := fourier (N a η) X * e.run.A .plus x X + fourier (-N a η) X * e.run.A .minus x X
    slow a η x ∈ a.window ∧ ‖u₀ (slow a η x) X - Real.sqrt η • s‖ ≤ price d₀ b * η^(3/2:ℝ) := by
  have he := e.run.data.room.ep
  have hs := h x hx 0 (by rw [abs_zero]; have := e.fit.Rpos; positivity)
  rw [center_eq] at hs
  simp only [AddCircle.coe_zero,add_zero] at hs
  refine ⟨e.window ((slow_mono he).monotone.mapsTo_Icc hx),?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (center a η X (e.U x)) _).trans
    ((add_le_add hs (analysis_bound e hA hx)).trans
      (power he e.run.data.room.small.2 (Fast.vertex_far e x) hn))

end Emission.RealAxis
end DelayedHopf
