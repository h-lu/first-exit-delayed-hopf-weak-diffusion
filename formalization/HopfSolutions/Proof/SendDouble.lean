module

public import HopfSolutions.Proof.SendScaleQ

/-! Passage to the two limits in the correct order, without uniform convergence in the height. -/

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

open ReturnMap

lemma two_limits [l.NeBot] {U : ℝ → ι → ℝ} {Q : ι → ℂ} {V E : ℝ → ℝ}
    (h : ∀ᶠ y in atTop, ∀ᶠ j in l, Link B (E y) (U y j) ‖Q j‖)
    (ht : ∀ᶠ y in atTop, Tendsto (U y) l (𝓝 (V y)))
    (hu : Tendsto V atTop (𝓝 r)) (hr : 0 ≤ r) (he : Tendsto E atTop (𝓝 0)) :
    Tendsto Q l (𝓝 0) ↔ r = 0 := by
  constructor
  · intro hq
    have hh : ∀ᶠ y in atTop, V y ≤ B*(0+E y) := by
      filter_upwards [h,ht] with y hy hv
      have hw : Tendsto (fun j => ‖Q j‖) l (𝓝 0) := by simpa using hq.norm
      exact le_of_tendsto_of_tendsto hv ((hw.add_const _).const_mul B)
        (hy.mono (fun _ hj => hj.backward))
    have hx := le_of_tendsto_of_tendsto hu ((he.const_add 0).const_mul B) hh
    simpa using le_antisymm (show r ≤ 0 by simpa using hx) hr
  rintro rfl
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hh : Tendsto (fun y => B*(V y + E y)) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (hu.add he).const_mul B
  obtain ⟨y,hy,hv,hw⟩ := (h.and (ht.and (hh.eventually (gt_mem_nhds hε)))).exists
  filter_upwards [hy, ((hv.add_const (E y)).const_mul B).eventually
    (gt_mem_nhds hw)] with j hj hu'
  rw [dist_zero_right]
  exact hj.forward.trans_lt hu'

end Emission
end DelayedHopf
