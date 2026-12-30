module

public import HopfSolutions.Proof.SendDouble

/-! Equivalence between vanishing of the measured vertex amplitudes and the outgoing coefficient. -/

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

open ZeroMode.Scalar

def unitPrice (a : Data) (x : ℝ) :=
  unit a false .direct / (Real.exp x * power ‖a.Λ‖)

lemma unitPrice_pos (a : Data) (x : ℝ) : 0 < unitPrice a x :=
  div_pos (unit_pos ..) (mul_pos (Real.exp_pos _) (power_pos (norm_pos_iff.mpr Data.Valid.Λ_ne)))

lemma readout_vert (a : Data) (x y : ℝ) (t : ℂ) :
    readout a (vertical x y) t = ‖gauge (vertical x y)*t‖ * unitPrice a x := by
  rw [readout,unitPrice,norm_mul,gauge_norm,vert_re,depth,norm_div,power,
    Real.div_rpow (norm_nonneg _) (norm_nonneg _),power]
  have hp := Real.exp_pos x
  field_simp

lemma scale_limit (a : Data) (x : ℝ) :
    Tendsto (fun y => scale3 (depth a (vertical x y))) atTop (𝓝 0) := by
  have he : Tendsto (fun y => depth a (vertical x y)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun y : ℝ => y / ‖a.Λ‖)
      (fun y => ?_) (tendsto_id.atTop_div_const (norm_pos_iff.mpr Data.Valid.Λ_ne))
    rw [depth,norm_div]
    exact div_le_div_of_nonneg_right (vert_ge ..) (norm_nonneg _)
  refine ((tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).comp he).inv_tendsto_atTop.congr' ?_
  filter_upwards [he.eventually (eventually_gt_atTop 0)] with y hy
  rw [scale_alt hy,Real.rpow_neg hy.le]
  rfl

theorem Settles.reverse [l.NeBot] (h : Settles a b ω l Y) (cfg : Configuration d₀ b B)
    (hc : Outgoing a b Y c) :
    Tendsto (fun j => (ω j).Q a b) l (𝓝 0) ↔ c = 0 := by
  let z := vertical b.Kstar
  have hz (y) : z y ∈ half b := vert_mem le_rfl _
  have ha := d₀.margins.valid
  have ht : Tendsto (fun y => readout a (z y) (slowMode a Y (z y))) atTop
      (𝓝 (‖c‖ * unitPrice a b.Kstar)) := by
    simp_rw [z,readout_vert]
    exact (hc b.Kstar le_rfl).1.norm.mul_const _
  rw [two_limits (U := fun y j => readout a (z y) (offset a (ω j) (z y) .direct))
    (B := tripCost d₀ b) _ _ ht
    (mul_nonneg (norm_nonneg _) (unitPrice_pos ..).le) (scale_limit a b.Kstar)]
  · simp [(unitPrice_pos a b.Kstar).ne']
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    exact h.toFamily.compare_Q cfg (vert_re ..) ((vert_im ..).ge.trans' hy)
  · exact Eventually.of_forall fun y =>
      ((((h.at_z (z y) (hz y) false .direct 0).sub (h.input ha .direct)).norm.mul_const
        (unit a false .direct)).mul_const _)

end Emission
end DelayedHopf
