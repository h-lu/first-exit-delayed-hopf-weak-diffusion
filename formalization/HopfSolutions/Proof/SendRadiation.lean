module

public import HopfSolutions.Proof.JumpIdentity
public import HopfSolutions.Proof.ArcExceptional

/-! Radiation, including the translation, its uniqueness, both vanishing tests and the exact coefficient. -/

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

theorem signal_law (cfg : Configuration d₀ b B) (law : ArcLaw)
    (hf : Family a b seq atTop) (hy : Converges a b seq Y) :
    InnerSystem a b Y ∧ InnerBounds a b Y ∧ SentSignal a b seq Y := by
  have h := hf.settles hy
  have ha := d₀.margins.valid
  have hs := h.system cfg.fit cfg.pos
  have hd := h.bounds cfg
  obtain ⟨D,hm⟩ := Bromwich.model ha cfg.fit.room hy hs hd
  obtain ⟨S,ho⟩ := h.outgoing cfg
  obtain ⟨c,hc⟩ := hm.shift
  have hi := Jump.identity hm ho hc law
  have ht := hm.translation hc
  have hn := input_ne ha h.units.1 .direct
  have hr := input_ratio ha h.units.1
  refine ⟨hs,hd,hn,hr,S,c,ho,ht,fun t h₁ => translation_unique ha law h₁ ht,
    h.reverse cfg ho,hi,?_⟩
  intro hp hz
  rw [hz,mul_zero] at hi
  exact mul_ne_zero (Complex.exp_ne_zero _) (Arc.noncancel ha.p_mem hp _ _ hn hr) hi

theorem radiation (cfg : Configuration d₀ b B) (law : ArcLaw) : RadiationLaw a b χ₀ := by
  refine ⟨fun X => ⟨forcing_real a X,source_positive d₀.margins.valid X⟩,
    exist_sample cfg.fit cfg.pos,?_⟩
  intro seq hη hχ h
  have hf : Family a b seq atTop := ⟨hη,hχ,h⟩
  exact ⟨hf.convergence cfg.fit cfg.pos,fun _ hy => signal_law cfg law hf hy⟩

end Emission
end DelayedHopf
