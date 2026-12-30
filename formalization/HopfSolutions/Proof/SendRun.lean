module

public import HopfSolutions.Proof.SendPlain

/-! Retain the actual entrance, transport and reconstruction data in the uniform estimates. -/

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

structure Analysis (d₀ : UniformData a χ₀ h₀ g₀) (b : Setup) (B η χ : ℝ) (X : Space)
    (u : Trajectory) where
  fit : d₀.Fits B b
  G : Trace
  U : ℂ → Jet
  V : ℂ → Jet
  W : Space → Factors
  P₀ : DiskFlow.Pair
  run : Run a b η χ χ₀ B d₀.ρ d₀.κ d₀.C d₀.K d₀.L d₀.H X (frame a b η χ X)
    G U V W (correctorVector a χ)
  record : Section.Record a η χ (frame a b η χ X).left (3*a.Y/2) d₀.w d₀.R d₀.M u run.A G P₀
  precision : Rebuild.Precision a b η χ₀ B d₀.R d₀.M
  window : Icc (slow a η (frame a b η χ X).left) (slow a η (frame a b η χ X).right) ⊆ a.window

theorem uniform_analysis (fit : d₀.Fits B b) (hb : 0 < B) :
    Uniform a χ₀ fun η χ u => ∀ X, Nonempty (Analysis d₀ b B η χ X u) := by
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
    with η hf hc hr hq hp hw hd he ht hE χ hχ u hu X
  obtain ⟨A,hA,_⟩ := (boundedPair ha η χ).1
  obtain ⟨W,hW,_⟩ := Sector.family ha hA
  have hs := hf χ hχ X
  have hv := hc χ hχ A hA W hW X hs
  have hy := hs.early
  rw [fit.h] at hy
  obtain ⟨G,J₀,hG⟩ := hE χ hχ u hu A hA _ hs.left hy
  obtain ⟨U,V,hU,_⟩ := hq χ hχ hs hG X
  refine ⟨fit,G,U,V,W,J₀,⟨d₀.D,A,rfl,hs,fit.size,d₀.levels,(max_le_iff.mp fit.radius).2,fit.sufficient,
    fun _ hz => fit.spare hs hz,fun z hz => ht z (hs.bounded hz),hW,hv,hU,
    fun _ hz => fit.start hs hv hA hW hG (hr _ hs) hU hz,
    d₀.disk,d₀.reserve,hd⟩,hG,hp,hs.time_window ?_⟩
  intro x hx
  have := ha.Y_pos
  have := ha.p_pos
  have := d₀.height
  exact hw x (hx.trans (le_mul_of_one_le_right (by positivity) he.2.2.1))

end Emission
end DelayedHopf
