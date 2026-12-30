module

public import HopfSolutions.Proof.FinishSetup

/-! Construction for a fixed center from an analytic entrance record. -/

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


lemma start (hs : Shape a b η d₀.D F)
    (hc : Atlas.Cover a η χ W v X F d₀.ρ d₀.κ d₀.C)
    (hA : CarrierPair a η χ A) (hW : ContinuedFamily a η χ A W)
    (rec₀ : Section.Record a η χ F.left (3*a.Y/2) d₀.w d₀.R d₀.M u₀ A G J₀)
    (hw : F.rad b η F.left ∈ Ioc 0 (initialRoom a d₀.R))
    (data₀ : Construction a b η χ χ₀ B X F G U V) (ht : t ∈ wall a F.left F.right) :
    Edge.Start a η χ W v X (bigDegree b η) t (F.rad b η t.re) d₀.K (U t) := by
  rw [data₀.sol.solution.start ht]
  have hp : F.rad b η F.left ≤ d₀.R/2 := by
    have hh := hw.2
    unfold initialRoom at hh
    linarith only [hh,min_le_left d₀.R a.σ,d₀.radius]
  rw [ht.2]
  exact start_mono (Edge.initial hs fit.size hc d₀.levels.disk hA hW rec₀ d₀.radius hw.1.le
    hp ht _) hs.pos d₀.large

lemma at_center (hs : Shape a b η d₀.D (frame a b η χ X))
    (hc : Atlas.Cover a η χ W v X (frame a b η χ X) d₀.ρ d₀.κ d₀.C)
    (hA : CarrierPair a η χ A) (hW : ContinuedFamily a η χ A W)
    (rec₀ : Section.Record a η χ (frame a b η χ X).left (3*a.Y/2) d₀.w d₀.R d₀.M u₀ A G J₀)
    (hw : (frame a b η χ X).rad b η (frame a b η χ X).left ∈ Ioc 0 (initialRoom a d₀.R))
    (data₀ : Construction a b η χ χ₀ B X (frame a b η χ X) G U V)
    (hp : Rebuild.Precision a b η χ₀ B d₀.R d₀.M)
    (hd : Real.exp (-B/η) ≤ η^3)
    (ht : ∀ z : ℂ, ‖z‖ ≤ d₀.D+(2+a.Y/a.p)+3*a.Y/2 → Detuning a η d₀.L z)
    (hi : ∀ x : ℝ, |x| ≤ d₀.D+(2+a.Y/a.p) → slow a η x ∈ a.window) :
    PassageAt a b η χ B d₀.ρ (d₀.bound b) u₀ W v X := by
  let e : Run a b η χ χ₀ B d₀.ρ d₀.κ d₀.C d₀.K d₀.L d₀.H X (frame a b η χ X) G U V W v :=
    ⟨d₀.D,A,rfl,hs,fit.size,d₀.levels,(max_le_iff.mp fit.radius).2,fit.sufficient,
      fun _ hz => fit.spare hs hz,fun z hz => ht z (hs.bounded hz),hW,hc,data₀,
      fun _ hz => fit.start hs hc hA hW rec₀ hw data₀ hz,
      d₀.disk,d₀.reserve,hd⟩
  exact e.conclusion d₀.radius d₀.price rec₀ hp (hs.time_window hi)
end UniformData.Fits

end Completion
end DelayedHopf
