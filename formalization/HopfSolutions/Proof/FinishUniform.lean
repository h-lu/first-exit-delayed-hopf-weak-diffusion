module

public import HopfSolutions.Proof.FinishInstance

/-! The prescribed setup works uniformly over phases, solutions and spatial centers. -/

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

variable {h₀ g₀ : ℝ}

namespace UniformData.Fits
variable {d₀ : UniformData a χ₀ h₀ g₀} (fit : d₀.Fits B b)
include fit


theorem uniform (hb : 0 < B) :
    Uniform a χ₀ fun η χ u =>
      BoundedPair a η χ ∧ ∃ A W v, CarrierPair a η χ A ∧ ContinuedFamily a η χ A W ∧
      Corrector a χ v ∧ ∀ X, PassageAt a b η χ B d₀.ρ (d₀.bound b) u W v X := by
  have ha := d₀.margins.valid
  have h₁ := d₀.frames b fit.h fit.g fit.room
  have h₂ := d₀.cover b fit.h fit.g fit.minimum
  have h₃ := entry_radius ha d₀.radius fit.Rpos fit.limit d₀.D
  have h₄ := Growth.construct ha d₀.radius d₀.price (max_le_iff.mp fit.degree).1
    (max_le_iff.mp fit.radius).1 fit.limit d₀.D
  have h₅ := Rebuild.precision (b := b) ha (max_le_iff.mp fit.degree).2 d₀.radius d₀.price
    d₀.levels.phase
  have h₆ := Initial.window_real ha (B := d₀.D+(2+a.Y/a.p))
  filter_upwards [h₁,h₂,h₃,h₄,h₅,h₆,negligible hb,eta_small,d₀.tune,d₀.records]
    with η hf hc hr hq hp hw hd he ht hE χ hχ u hu
  have hj := boundedPair ha η χ
  obtain ⟨A,hA,_⟩ := hj.1
  obtain ⟨W,hW,_⟩ := Sector.family ha hA
  refine ⟨hj,A,W,correctorVector a χ,hA,hW,corrector_valid a χ,fun X => ?_⟩
  have hs := hf χ hχ X
  have hv := hc χ hχ A hA W hW X hs
  have hy := hs.early
  rw [fit.h] at hy
  obtain ⟨G,J₀,hG⟩ := hE χ hχ u hu A hA _ hs.left hy
  obtain ⟨U,V,hU,_⟩ := hq χ hχ hs hG X
  apply fit.at_center hs hv hA hW hG (hr _ hs) hU hp hd ht
  intro x hx
  have := ha.Y_pos
  have := ha.p_pos
  have := d₀.height
  exact hw x (hx.trans (le_mul_of_one_le_right (by positivity) he.2.2.1))
end UniformData.Fits

theorem law (hm : Margins a h₀ g₀) (hc : 0 < χ₀) :
    PassageLaw a χ₀ h₀ g₀ := by
  obtain ⟨d₀⟩ := uniform_data hm hc
  intro B hB
  refine ⟨degree a χ₀ B,degree_gt ..,fun c hC => ⟨radius a c d₀.H,radius_gt ..,fun r hR =>
    ⟨slope a d₀.R d₀.κ,slope_pos hm.valid d₀.radius d₀.levels.disk,fun k hk =>
      ⟨d₀.clearance c r k,d₀.clearance_gt ..,fun j hj => ?_⟩⟩⟩⟩
  let b : Setup := ⟨h₀,g₀,c,r,k,j,1⟩
  have fit : d₀.Fits B b := ⟨rfl,rfl,hC,hR,hk,hj⟩
  exact ⟨d₀.ρ,d₀.bound b,d₀.cutoff.pos,d₀.cutoff.small,d₀.bound_pos b,fit.uniform hB⟩

end Completion
end DelayedHopf
