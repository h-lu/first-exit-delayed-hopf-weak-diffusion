module

public import HopfSolutions.Proof.ZeroThrough

/-! Entrance estimates all the way to the first vertical line of a shifted comparison. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ZeroMode

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

open Estimates

def leftCost (a : Data) (b : Setup) (ρ C K L H : ℝ) :=
  throughCost a b ρ C K L H K

lemma compact_region (h : Scene a b η χ χ₀ ρ κ C K L H F) : IsCompact h.region :=
  (compact_triangle h.valid F.left F.right).inter_right
    (isClosed_le Complex.continuous_re continuous_const)

namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (q : Prepared h)
include q


theorem before (hz : z ∈ h.region) (hl : left F ρ z) (i : Channel) :
    Estimates.error h i z ≤ leftCost a b ρ C K L H*η := by
  let S := {t ∈ h.region | t.re ≤ z.re}
  have hs : IsCompact S := (compact_region h).inter_right
    (isClosed_le Complex.continuous_re continuous_const)
  have hr (t) (ht : t ∈ S) : ρ ≤ F.dist a t :=
    far h.size (Or.inl (fun x hx => ht.2.trans (hl x hx)))
  refine q.through hs (fun _ ht => ht.1) hr h.level.Kpos.le le_rfl ?_ ⟨hz,le_rfl⟩ i
  intro t ht j
  rcases ht.1.1.1.eq_or_lt with hx|hx
  · exact Or.inl ((h.start _ ⟨ht.1.1,hx.symm⟩).zero j)
  right
  refine ⟨F.left,hx,fun s hy => ⟨(build h ht.1 j le_rfl).stays hy,?_⟩⟩
  rw [(velocity_slope h.valid j 0).re]
  exact hy.2.trans ht.2

lemma start_upper (hz : z ∈ h.region) (hl : left F ρ z) (hu : upper a F ρ z) :
    size h .upper .direct z ≤ (leftCost a b ρ C K L H + changeCost a ρ L)*η := by
  rw [add_mul]
  exact (q.corrected_size hz (in_upper h.shape h.size hz.1 hu) _).trans
    (add_le_add (q.before hz hl _) (change_le a L h.level.pos (far h.size (Or.inl hl))
      h.ep le_rfl))
end Prepared

end ZeroMode
end DelayedHopf
