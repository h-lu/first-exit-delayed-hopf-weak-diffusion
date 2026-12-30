module

public import HopfSolutions.Proof.TransferPoints

/-! The original selected signal obeys the joint interference test up to the enlarged sublevel. -/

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

namespace Choice
variable (q : Choice a χ₀ B b)
include q

lemma wide_lattice : Lattice a (enlarge b).g₀ :=
  (configuration_valid q.wider q.pos).2

lemma wide_chosen :
    Uniform a χ₀ fun η χ u => ∀ X ∈ sublevel a η (enlarge b).g₀,
      ∃ o, Represents a (enlarge b) η χ u X o := by
  filter_upwards [q.prepared.2 b.ball le_rfl,matching q.wide_lattice,self_mem_nhdsWithin]
    with η hs hm he χ hc u hu X hx
  obtain ⟨z,t,ht⟩ := hm χ X hx
  apply represents he hu hx _ ht
  rw [signal_enlarge,produces_enlarge]
  exact ((hs χ hc u hu).2.2 X hx).1

lemma wide_test (law : ArcLaw) : PhaseTest a (enlarge b) := by
  intro e p X u he hχ hu
  let d := enlarge b
  have m : Moving a d e p u X atTop := ⟨he,hχ,hu⟩
  obtain ⟨_,_,hd⟩ := point_bounds q.wider.fit q.wider.pos q.phase q.pos q.wide_ball
  let _ : Nonempty Sample := ⟨⟨0,0,0,0,0,0,0,0⟩⟩
  let ω := fun j => Classical.epsilon (Represents a d (e j) (p j) (u j) (X j))
  have ho : ∀ᶠ j in atTop, Represents a d (e j) (p j) (u j) (X j) (ω j) :=
    (m.apply q.phase q.wide_chosen).mono fun _ hj => Classical.epsilon_spec hj
  have hf : Family a d ω atTop := ⟨he.congr' (ho.mono fun _ h => h.eta.symm),
    hχ.congr' (ho.mono fun _ h => h.phase.symm),ho.mono fun _ h => h.valid⟩
  have h₁ : (fun j => (ω j).Q a d) =ᶠ[atTop] fun j => (signal a d (e j) (p j) (u j) (X j)).2 :=
    ho.mono fun _ h => h.readout
  have h₂ : (fun j => fieldTest a (ω j)) =ᶠ[atTop] fun j => interference a (e j) (p j) (X j) := by
    filter_upwards [ho] with j h
    rw [fieldTest,h.eta,h.phase,h.center]
  rw [← tendsto_congr' h₂,← sample_test hf (radiation q.wider law),tendsto_congr' h₁]
  have hr := m.error q.phase hd
  constructor
  · intro ht
    simpa only [d,sub_sub_cancel,sub_zero] using ht.sub hr
  intro ht
  simpa only [sub_add_cancel,add_zero] using hr.add ht

end Choice

end Transfer
end DelayedHopf
