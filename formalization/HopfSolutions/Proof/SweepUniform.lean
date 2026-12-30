module

public import HopfSolutions.Proof.SweepFamily

/-! Uniform existence on the near sublevel before the choice of a displacement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Passage Tracks Carrier Scaled Modal
open DelayedHopf.Growth hiding amp part
open Segment
open Spectral hiding second

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c ξ : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}

variable {n : ℤ}

open ZeroMode
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

open Completion
variable {D Y w₀ R₀ M₀ : ℝ} {q : Bool} {u₀ : Trajectory} {J₀ : DiskFlow.Pair}

variable {h₀ g₀ : ℝ}

variable {d₀ : Settings a χ₀ h₀ g₀}

theorem Settings.Fits.uniform (fit : d₀.Fits B b) (hb : 0 < B) :
    Uniform a χ₀ fun η χ u =>
      ∃ A W v, CarrierPair a η χ A ∧ ContinuedFamily a η χ A W ∧
      Corrector a χ v ∧ ∀ X ∈ sublevel a η b.g₀, Nonempty (Family d₀ b η χ B X u A W v) := by
  have ha := d₀.margins.valid
  have h₁ := d₀.frames b fit.h fit.g fit.room
  have h₂ := d₀.cover b fit.h fit.g fit.minimum
  have h₃ := entry_radius ha d₀.base.1 fit.Rpos fit.limit d₀.D
  have h₄ := Sweep.construct ha d₀.base d₀.half d₀.price (max_le_iff.mp fit.degree).1
    (max_le_iff.mp fit.radius).1 fit.limit d₀.D
  filter_upwards [h₁,h₂,h₃,h₄,negligible hb,d₀.tune,d₀.records]
    with η hf hc hr hq hd ht hE χ hχ u hu
  obtain ⟨A,hA,_⟩ := (boundedPair ha η χ).1
  obtain ⟨W,hW,_⟩ := Sector.family ha hA
  refine ⟨A,W,correctorVector a χ,hA,hW,corrector_valid a χ,fun X hx => ?_⟩
  have hs := hf χ hχ X
  obtain ⟨hs₀,hv⟩ := hc χ hχ A hA W hW X hs hx
  have hy := hs.early
  rw [fit.h] at hy
  obtain ⟨G,J₀,hG⟩ := hE χ hχ u hu A hA _ hs.left hy
  have he : d₀.SectionBoard b η χ X (frame a b η χ X) A W (correctorVector a χ) G J₀ u :=
    ⟨hs,fit.size,hA,hW,hv,hs₀,d₀.levels.disk,d₀.open_space,d₀.open_time,hG,d₀.radius,
      d₀.positive,d₀.inside,d₀.lift,(le_min_iff.mp d₀.move).1⟩
  have hh : ∀ ξ : ℂ, ‖ξ‖ < d₀.s →
      ∃ U V, Nonempty (InstanceAt d₀ b η χ B X ξ G U V W (correctorVector a χ)) := by
    intro ξ hz
    obtain ⟨U,V,hU,_⟩ := hq χ hχ hs hG X ξ (hz.le.trans d₀.width) (he.small hz)
      (le_min_iff.mp (d₀.displaced he hz)).1
    exact ⟨U,V,fit.trial he hz (hr _ hs) hd ht hU⟩
  choose! U V hU using hh
  exact ⟨fit,hx,G,J₀,he,U,V,fun _ h => (hU _ h).some⟩

end Sweep
end DelayedHopf
