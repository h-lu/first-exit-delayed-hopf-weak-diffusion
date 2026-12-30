module

public import HopfSolutions.Proof.SendRotation

/-! The actual jet of any valid sample has the bounds of the constructed solution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample} {ζ : ι → ℂ} {q : Bool}

structure Point (d₀ : UniformData a χ₀ h₀ g₀) (b : Setup) (B : ℝ) (o : Sample) (z : ℂ) : Prop where
  valid : o.Valid a b
  run : Nonempty (Analysis d₀ b B o.η o.χ o.X o.u)
  inside : contains a b o z

lemma Family.point (h : Family a b ω l) (fit : d₀.Fits B b) (hb : 0 < B) (R : ℝ) :
    ∀ᶠ j in l, ∀ z ∈ cap b R, Point d₀ b B (ω j) z := by
  filter_upwards [h.ok,h.analysis fit hb,h.inside fit hb R] with j hv he ht z hz
  exact ⟨hv,he,ht z hz⟩

namespace Point
variable (h : Point d₀ b B o z)
include h

lemma eq (e : Analysis d₀ b B o.η o.χ o.X o.u) : o.U (o.time a z) = e.U (o.time a z) :=
  e.agrees h.valid.2.1 h.valid.2.2.2.1 h.inside

lemma budget :
    Budget o.η ((moving a b o).dist a (o.time a z)) (bigDegree b o.η)
      ((moving a b o).rad b o.η (o.time a z).re) d₀.K (o.U (o.time a z)) := by
  obtain ⟨e⟩ := h.run
  rw [h.eq e]
  exact e.run.budget h.inside (e.run.extended _ ⟨h.inside,h.inside.2.1⟩)

lemma lines : Lines (o.U (o.time a z)) := by
  obtain ⟨e⟩ := h.run
  rw [h.eq e]
  exact e.run.data.sol.solution.good.lines h.inside

lemma short : Short (bigDegree b o.η) (o.U (o.time a z)) := by
  obtain ⟨e⟩ := h.run
  rw [h.eq e]
  exact e.run.data.sol.solution.short _ h.inside

lemma space : o.η ≤ (moving a b o).rad b o.η (o.time a z).re := by
  obtain ⟨e⟩ := h.run
  have hr := e.run.data.room
  exact (le_mul_of_one_le_left hr.ep.le hr.Rgt.le).trans
    (rad_lower _ hr.Rpos hr.ep hr.spare h.inside.2.1)

lemma phys (q : Bool) (i : Channel) : Estimate 1 (physical a o z q i) d₀.K :=
  moment_mass (raw_mass h.budget q) h.budget.radius.le i

lemma modes (q : Bool) (i : Channel) : Estimate 1 (piece a o z q i) (d₀.K / unit a q i) := by
  have hs := h.valid.2.2.2.2
  intro T
  rw [le_div_iff₀ (unit_pos ..),Finset.sum_mul]
  apply le_trans _ (h.phys q i T)
  apply Finset.sum_le_sum
  intro n _
  rw [piece_eq,norm_div,rotate_abs hs.1 hs.2.1,mul_one,mul_one,mul_assoc,
    div_mul_cancel₀ _ (unit_pos ..).ne']

lemma bound (q : Bool) (i n d) :
    ‖raw o.η q (o.U (o.time a z)) i n d‖ * o.η^d ≤ d₀.K :=
  raw_small h.budget h.short h.space q i n d
end Point

end Emission
end DelayedHopf
