module

public import HopfSolutions.Proof.TransferSetup

/-! The canonical projection and the variation are independent of every realization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Fast

open Tracks Passage Spectral
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s t T A M D : ℝ}
variable {z c : ℂ} {I : Set ℝ} {i : Channel} {X : Space} {m d : ℕ} {n : ℤ}
variable {J P Q : Jet} {U V W : ℝ → Jet} {p q : ℤ → ℝ}
variable {F : System}

open Completion Emission
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀} {u₀ : Trajectory}

def selected (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (X : Space) : Jet :=
  Classical.epsilon fun P => ∃ G Φ, Transport a b η χ X u G Φ ∧ P = projection a b η χ X Φ

def solution (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (X : Space) :=
  stable a b η χ X (selected a b η χ u X)

def variations (a : Data) (b : Setup) : Variations :=
  fun η χ u X => variation η (selected a b η χ u X) (solution a b η χ u X)

lemma selected_eq (e : Analysis d₀ b B η χ X u₀) (hx : X ∈ sublevel a η b.g₀) :
    selected a b η χ u₀ X = projection a b η χ X e.U := by
  have hh : ∃ P, ∃ G Φ, Transport a b η χ X u₀ G Φ ∧ P = projection a b η χ X Φ :=
    ⟨_,e.G,e.U,e.transport hx,rfl⟩
  obtain ⟨G,Φ,hg,hp⟩ := Classical.epsilon_spec hh
  exact hp.trans (projection_eq e hx hg)

theorem canonical (fit : d₀.Fits B b) (hb : 0 < B) (hc : 0 < χ₀)
    (hp : 0 < b.ball) (hm : 8*physicalCost d₀.ρ d₀.K ≤ b.ball) (hM : b.ball ≤ M) :
    Uniform a χ₀ fun η χ u => ∀ X ∈ sublevel a η b.g₀,
      Validated a b η χ X (selected a b η χ u X) M ∧
      signal a b η χ u X = pair a η X (selected a b η χ u X) (solution a b η χ u X) ∧
      ∀ G Φ, Transport a b η χ X u G Φ → selected a b η χ u X = projection a b η χ X Φ := by
  have ha := d₀.margins.valid
  have h₁ := d₀.frames b fit.h fit.g fit.room
  have h₂ := degree_eventually ((degree_gt ..).le.trans fit.degree)
  have h₃ := validated ha hc.le hp hM hm (d₀.D+(2+a.Y/a.p))
  filter_upwards [uniform_analysis fit hb,h₁,h₂,h₃,eta_small]
    with η h hf hd hv he χ hχ u hu X hx
  obtain ⟨e⟩ := h χ hχ u hu X
  have ht := (hf χ hχ X).real_bound (contains e hx)
  have hh := hv χ hχ X ht _ (projected e hx hd
    ⟨(width_pos he.1).le,width_eta ⟨he.1,he.2.1⟩⟩).bound
  rw [solution,selected_eq e hx]
  exact ⟨hh,unique_output e hx hh (produces_le (specified e hx hh hM).1 hM),
    fun _ _ hh => (projection_eq e hx hh).symm⟩

theorem variation_law (q : Transfer.Choice a χ₀ B b) :
    VariationLaw a b χ₀ (variations a (Transfer.enlarge b)) := by
  intro M hM
  filter_upwards [canonical q.wider.fit q.wider.pos q.phase q.pos q.wide_ball hM]
    with η h χ hχ u hu X hx G Φ ht
  obtain ⟨hv,_,hp⟩ := h χ hχ u hu X hx
  intro _ S hs
  have he := hp G Φ (Transfer.transport_enlarge.mpr ht)
  have hh : Mixed a (Transfer.enlarge b) η χ X
      (selected a (Transfer.enlarge b) η χ u X) M S := by rw [he]; exact hs
  have h₀ := hv.2 S hh (left_mem_Icc.mpr (terminal_nn η))
  change variations a (Transfer.enlarge b) η χ u X = variation η
    (projection a (Transfer.enlarge b) η χ X Φ) S
  rw [← he,variations,solution]
  simp only [variation,h₀]

end Fast
end DelayedHopf
