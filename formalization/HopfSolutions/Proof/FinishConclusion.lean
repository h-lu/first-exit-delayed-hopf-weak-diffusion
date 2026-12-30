module

public import HopfSolutions.Proof.FinishRun
public import HopfSolutions.Proof.RebuildFinal

/-! One and the same transport realizes both comparisons, the defect and physical reconstruction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Completion

open Passage Tracks Spectral Carrier Scaled Modal Segment ZeroMode
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}
variable {D Y w₀ R₀ M₀ : ℝ} {n : ℤ} {q : Bool} {u₀ : Trajectory} {J₀ : DiskFlow.Pair}

def finalCost (a : Data) (b : Setup) (χ₀ ρ C K L H : ℝ) :=
  max (localCost a b χ₀ ρ C K L H) (physicalCost ρ K)

lemma final_pos (a : Data) (b : Setup) (χ₀ C L H : ℝ) (hρ : 0 < ρ) (hk : 0 < K) :
    0 < finalCost a b χ₀ ρ C K L H := by
  have := amp_pos hρ
  exact lt_max_of_lt_right (by unfold physicalCost; positivity)

theorem Run.conclusion (e : Run a b η χ χ₀ B ρ κ C K L H X F G U V W v)
    (hr : 0 < R) (hk : 0 < M)
    (rec₀ : Section.Record a η χ F.left (3*a.Y/2) w R M u₀ A G J₀)
    (hp : Rebuild.Precision a b η χ₀ B R M)
    (hw : Icc (slow a η F.left) (slow a η F.right) ⊆ a.window) :
    PassageAt a b η χ B ρ (finalCost a b χ₀ ρ C K L H) u₀ W v X := by
  have hs := e.slice e.extended
  have ho := e.shape.ordered
  have hy := e.shape.height.le
  have hg := restricted_section rec₀ hy
  have ht := hs.finish rfl ho hg
  have he := Rebuild.reconstruction hs ho.le hy rec₀ hr hk hp hw
    (fun _ h => e.on_axis (le_max_right (localCost a b χ₀ ρ C K L H) _) h)
  have hn : X ∈ sublevel a η b.g₀ → Transport a b η χ X u₀ G U := by
    apply near_transport
    rw [← e.attached]
    exact ht.1
  unfold PassageAt
  rw [← e.attached]
  exact ⟨G,U,ht.1,hn,e.local_bounds (le_max_left ..),ht.2,he⟩

lemma negligible (hb : 0 < B) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Real.exp (-B/η) ≤ η^3 := by
  have ht : Tendsto (fun η : ℝ => 3*(η*DelayedHopf.L η)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_eta_L.const_mul 3
  filter_upwards [eta_small,ht.eventually (ge_mem_nhds hb)] with η he hh
  have hη := he.1
  rw [L_eq] at hh
  rw [← Real.exp_log (pow_pos hη 3),Real.exp_le_exp,Real.log_pow,div_le_iff₀ hη]
  push_cast
  linarith only [hh]

end Completion
end DelayedHopf
