module

public import HopfSolutions.Proof.TransferSamples

/-! Transferring the subsequence result to the first coordinate with a uniform comparison estimate. -/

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

def PointBounds (a : Data) (b : Setup) (χ₀ K : ℝ) :=
  Uniform a χ₀ fun η χ u => ∀ X ∈ sublevel a η b.g₀,
    let Z := signal a b η χ u X
    ‖Z.1‖ ≤ K ∧ ‖Z.2‖ ≤ K ∧ ‖Z.1-Z.2‖ ≤ K*η^(1/3:ℝ)

variable {e p : ι → ℝ} {u : ι → Trajectory} {X : ι → Space}

lemma Moving.error (m : Moving a b e p u X l) (hc : 0 < χ₀) (hd : PointBounds a b χ₀ K) :
    Tendsto (fun j => (signal a b (e j) (p j) (u j) (X j)).1 -
      (signal a b (e j) (p j) (u j) (X j)).2) l (𝓝 0) := by
  have h : Tendsto (fun j => K*(e j)^(1/3:ℝ)) l (𝓝 0) := by
    simpa only [Function.comp_apply,Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0),mul_zero] using
      ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).continuousAt.tendsto.comp
        (tendsto_nhdsWithin_iff.mp m.eta).1).const_mul K
  exact squeeze_zero_norm' ((m.apply hc hd).mono fun _ hj => hj.2.2) h

lemma Moving.equivalence [l.IsCountablyGenerated] (m : Moving a b e p u X l)
    (hc : 0 < χ₀) (hp : Prepared a b χ₀) (hl : Lattice a b.g₀)
    (hs : RadiationLaw a b χ₀) (hd : PointBounds a b χ₀ K) :
    Tendsto (fun j => (signal a b (e j) (p j) (u j) (X j)).1) l (𝓝 0) ↔
      Tendsto (fun j => interference a (e j) (p j) (X j)) l (𝓝 0) := by
  obtain ⟨ω,hf,ho⟩ := m.sample hc hp hl
  have h₁ : (fun j => (ω j).Q a b) =ᶠ[l] fun j => (signal a b (e j) (p j) (u j) (X j)).2 :=
    ho.mono fun _ h => h.readout
  have h₂ : (fun j => fieldTest a (ω j)) =ᶠ[l] fun j => interference a (e j) (p j) (X j) := by
    filter_upwards [ho] with j h
    rw [fieldTest,h.eta,h.phase,h.center]
  rw [← tendsto_congr' h₂,← sample_test hf hs,tendsto_congr' h₁]
  have he := m.error hc hd
  constructor
  · intro ht
    simpa only [sub_sub_cancel,sub_zero] using ht.sub he
  intro ht
  simpa only [sub_add_cancel,add_zero] using he.add ht

theorem phase_test (hc : 0 < χ₀) (hp : Prepared a b χ₀) (hl : Lattice a b.g₀)
    (hs : RadiationLaw a b χ₀) (hd : PointBounds a b χ₀ K) : PhaseTest a b := by
  intro e p X u he hχ hu
  exact (show Moving a b e p u X atTop from ⟨he,hχ,hu⟩).equivalence hc hp hl hs hd

end Transfer
end DelayedHopf
