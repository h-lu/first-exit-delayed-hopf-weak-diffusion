module

public import HopfSolutions.Proof.SendCompareQ

/-! The two endpoint observables after division by the physical scale. -/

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

open ZeroMode.Scalar ReturnMap

def readout (a : Data) (z c : ℂ) := ‖c‖ * unit a false .direct * power (depth a z)

lemma scale_product (he : 0 < η) (hr : 0 < r) :
    power (η*r) = power η * power r := Real.mul_rpow he.le hr.le

lemma small_price (he : 0 < η) (hr : 0 < r) : η * scale3 (η*r) / power η = scale3 r := by
  have hp := power_pos he
  rw [scale3,scale_product he hr,scale3]
  field_simp

lemma Family.compare_Q (h : Family a b ω l) (cfg : Configuration d₀ b B)
    (hz : z.re = b.Kstar) (hi : 0 ≤ z.im) :
    ∀ᶠ j in l, Link (tripCost d₀ b) (scale3 (depth a z))
      (readout a z (offset a (ω j) z .direct)) ‖(ω j).Q a b‖ := by
  have hr : 0 < depth a z :=
    depth_pos a ((zero_lt_one.trans cfg.fit.room).trans_eq hz.symm)
  have hd : Tendsto (fun j => dist₀ a (ω j) z) l (𝓝 0) := by
    simpa only [zero_mul,dist₀] using h.limit.mul_const (depth a z)
  have ht : z ∈ cap b ‖z‖ := mem_cap.mpr ⟨hz.ge,le_rfl⟩
  filter_upwards [h.point cfg.fit cfg.pos ‖z‖,
    hd.eventually (ge_mem_nhds d₀.cutoff.pos)] with j hp hj
  have hv := (hp z ht).valid
  have hh := (sample_splice (hp z ht) hz hi hj).divide (power_pos hv.1)
  rw [dist₀,small_price hv.1 hr,vertex_Q hv,amplitude_eq hv,scale_product hv.1 hr,
    mul_comm (power (ω j).η),← mul_assoc, mul_div_cancel_right₀ _ (power_pos hv.1).ne'] at hh
  exact hh

end Emission
end DelayedHopf
