module

public import HopfSolutions.Proof.ReconBounds
public import HopfSolutions.Proof.SendDepth

/-! The available radius absorbs both the initial and the lateral exponential losses. -/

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
variable {t₀ Z : ℝ}

lemma radius_lower (fit : d₀.Fits B b) : 4*(B+1) ≤ b.Rstar := by
  have ha := d₀.margins.valid
  have hc : degreeFloor B ≤ b.Cstar := (max_le_iff.mp fit.degree).2
  have hr : radiusFloor a b.Cstar ≤ b.Rstar := (max_le_iff.mp fit.radius).1
  have hC := (degreeFloor_gt B).trans_le hc
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hm : B+1 ≤ b.Cstar := by
    have h := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp
      ((le_max_right ..).trans hc)
    exact h.trans (mul_le_of_le_one_right (by linarith) hl)
  have hu : 4 ≤ unitCost a := by
    have hd := ha.D_pos
    exact le_trans (by linarith : 4 ≤ 2*(a.D+2))
      (le_mul_of_one_le_right (by positivity) (norm_one_le a))
  have hv := (max_le_iff.mp (max_le_iff.mp hr).2).1
  linarith only [hv,hm,mul_le_mul_of_nonneg_right hu (show 0 ≤ b.Cstar+2 by linarith)]

structure RoomAt (a : Data) (b : Setup) (η : ℝ) : Prop where
  small : b.Rstar*η ≤ 1
  width : b.Rstar*η/4 ≤ DampingEnergy.period
  frequency : Real.sqrt a.D*η^2*(N a η:ℝ) ≤ 2

lemma room_at (ha : a.Valid) (b : Setup) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), RoomAt a b η := by
  have ht : Tendsto (fun η => b.Rstar*η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using eta_tendsto.const_mul b.Rstar
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),
    ht.eventually (ge_mem_nhds DampingEnergy.period_pos),Contour.size_N ha] with η hs hw hn
  exact ⟨hs,by linarith [DampingEnergy.period_pos],hn.2.1⟩

end Emission
end DelayedHopf
