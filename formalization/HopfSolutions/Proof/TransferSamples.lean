module

public import HopfSolutions.Proof.TransferTest

/-! Constructing a sample with the selected second coordinate along a moving sequence. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Transfer

open Emission Completion

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s u L₀ M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample}

structure Represents (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (X : Space)
    (o : Sample) : Prop where
  eta : o.η = η
  phase : o.χ = χ
  center : o.X = X
  sol : o.u = u
  valid : o.Valid a b
  readout : o.Q a b = (signal a b η χ u X).2

lemma represents (he : 0 < η) (hu : Mild a η (-beta χ) u₀) (hx : X ∈ sublevel a η b.g₀)
    (hp : Produces a b η χ u₀ X b.ball (signal a b η χ u₀ X))
    (hm : MatchPhase a η χ X z t) : ∃ o, Represents a b η χ u₀ X o := by
  obtain ⟨G,U,ht,S,_,_,heq⟩ := hp
  let o : Sample := ⟨η,χ,X,u₀,G,U,z,t⟩
  refine ⟨o,rfl,rfl,rfl,rfl,⟨he,hx,hu,ht,hm⟩,?_⟩
  simpa [Sample.Q,o,truncate] using heq.symm

lemma chosen (hp : Prepared a b χ₀) (hl : Lattice a b.g₀) :
    Uniform a χ₀ fun η χ u => ∀ X ∈ sublevel a η b.g₀, ∃ o, Represents a b η χ u X o := by
  filter_upwards [hp.2 b.ball le_rfl,matching hl,self_mem_nhdsWithin] with η hs hm he χ hc u hu X hx
  obtain ⟨z,t,ht⟩ := hm χ X hx
  have hi := Clock.sublevel_mono a η (show b.g₀ ≤ 3*b.g₀/2 by linarith [hl.1]) hx
  exact represents he hu hx ((hs χ hc u hu).2.2 X hi).1 ht

structure Moving (a : Data) (b : Setup) (e p : ι → ℝ) (u : ι → Trajectory)
    (X : ι → Space) (l : Filter ι) : Prop where
  eta : Tendsto e l (𝓝[>] 0)
  phase : Tendsto p l (𝓝 0)
  ok : ∀ᶠ j in l, X j ∈ sublevel a (e j) b.g₀ ∧ Mild a (e j) (-beta (p j)) (u j)

variable {e p : ι → ℝ} {u : ι → Trajectory} {X : ι → Space}

lemma Moving.apply {F : ℝ → ℝ → Trajectory → Space → Prop}
    (m : Moving a b e p u X l) (hc : 0 < χ₀)
    (hf : Uniform a χ₀ fun η χ u => ∀ X ∈ sublevel a η b.g₀, F η χ u X) :
    ∀ᶠ j in l, F (e j) (p j) (u j) (X j) := by
  have ht : Tendsto (fun j => |p j|) l (𝓝 0) := by simpa using m.phase.abs
  filter_upwards [m.ok,ht.eventually (ge_mem_nhds hc),m.eta.eventually hf] with j h h₁ h₂
  exact h₂ _ h₁ _ h.2 _ h.1

lemma Moving.sample (m : Moving a b e p u X l) (hc : 0 < χ₀)
    (hp : Prepared a b χ₀) (hl : Lattice a b.g₀) :
    ∃ ω : ι → Sample, Family a b ω l ∧
      ∀ᶠ j in l, Represents a b (e j) (p j) (u j) (X j) (ω j) := by
  let _ : Nonempty Sample := ⟨⟨0,0,0,0,0,0,0,0⟩⟩
  let ω := fun j => Classical.epsilon (Represents a b (e j) (p j) (u j) (X j))
  have h : ∀ᶠ j in l, Represents a b (e j) (p j) (u j) (X j) (ω j) :=
    (m.apply hc (chosen hp hl)).mono fun _ hj => Classical.epsilon_spec hj
  exact ⟨ω,⟨m.eta.congr' (h.mono fun _ ho => ho.eta.symm),
    m.phase.congr' (h.mono fun _ ho => ho.phase.symm),h.mono fun _ ho => ho.valid⟩,h⟩

end Transfer
end DelayedHopf
