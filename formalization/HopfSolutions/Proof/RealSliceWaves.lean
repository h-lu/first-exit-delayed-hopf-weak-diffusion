module

public import HopfSolutions.Proof.RealSliceOrder

/-! The two-wave estimate for all admissible carrier pairs and both real time intervals. -/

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

theorem waves (fit : d₀.Fits B b) (hb : 0 < B) (hc : Accuracy a χ₀ B) :
    RealWaves a b χ₀ := by
  refine ⟨price d₀ b,price_pos d₀ b,?_⟩
  filter_upwards [named_analysis fit hb,hc b d₀,negligible (zero_lt_one : (0:ℝ) < 1)]
    with η ha hg hn χ hχ u hu A hA X
  obtain ⟨e,he⟩ := ha χ hχ u hu A hA X
  subst A
  have E := And.intro e.run.shape.ordered
    (fun x hx => estimate (x := x) e hA (hg χ hχ u hu X e) hn hx)
  by_cases h : X ∈ sublevel a η b.g₀ <;> simpa only [frame,h,ite_true,ite_false] using! E

end Emission.RealAxis
end DelayedHopf
