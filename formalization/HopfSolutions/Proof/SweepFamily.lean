module

public import HopfSolutions.Proof.SweepFits

/-! Moving solutions on a single displacement disk with a common entrance section. -/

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
abbrev InstanceAt (d₀ : Settings a χ₀ h₀ g₀) (b : Setup) (η χ B : ℝ) (X : Space) (ξ : ℂ)
    (G : Trace) (U V : ℂ → Jet) (W : Space → Factors) (v : Quad) :=
  Trial a b η χ χ₀ B d₀.ρ d₀.κ d₀.C d₀.K d₀.L d₀.H X ξ (frame a b η χ X) G U V W v

structure Family (d₀ : Settings a χ₀ h₀ g₀) (b : Setup) (η χ B : ℝ) (X : Space)
    (u₀ : Trajectory) (A : Waves) (W : Space → Factors) (v : Quad) where
  fit : d₀.Fits B b
  near : X ∈ sublevel a η b.g₀
  G : Trace
  J₀ : DiskFlow.Pair
  board : d₀.SectionBoard b η χ X (frame a b η χ X) A W v G J₀ u₀
  U : ℂ → ℂ → Jet
  V : ℂ → ℂ → Jet
  trial : ∀ ξ, ‖ξ‖ < d₀.s → InstanceAt d₀ b η χ B X ξ G (U ξ) (V ξ) W v

namespace Settings.Fits
variable (fit : d₀.Fits B b)
include fit

lemma trial (h : d₀.SectionBoard b η χ X (frame a b η χ X) A W v G J₀ u₀)
    (hz : ‖ξ‖ < d₀.s)
    (hw : (frame a b η χ X).rad b η (frame a b η χ X).left ∈ Ioc 0 (initialRoom a d₀.r))
    (hd : Real.exp (-B/η) ≤ η^3)
    (ht : ∀ z : ℂ, ‖z‖ ≤ d₀.D+(2+a.Y/a.p)+3*a.Y/2+1 → Detuning a η d₀.L z)
    (data₀ : Construction a b η χ χ₀ B X ξ (frame a b η χ X) G U V) :
    Nonempty (InstanceAt d₀ b η χ B X ξ G U V W v) := by
  refine ⟨⟨hz.le.trans d₀.small,d₀.D,A,rfl,h.shape,fit.size,d₀.levels,
    (max_le_iff.mp fit.radius).2,fit.sufficient,fun _ hz => fit.spare h.shape hz,?_,h.cont,
    h.all hz,data₀,?_,d₀.disk,d₀.reserve,hd⟩⟩
  · intro z he
    exact ht _ ((norm_add_le ..).trans
      (add_le_add (h.shape.bounded he) (le_min_iff.mp (d₀.displaced h hz)).1))
  intro t he
  rw [data₀.sol.solution.start he, he.2]
  apply h.initial he hz d₀.small _ d₀.large
  refine ⟨hw.1.le,?_⟩
  have hp := hw.2
  unfold initialRoom at hp
  linarith only [hp,min_le_left d₀.r a.σ,d₀.half,d₀.radius]

end Settings.Fits

end Sweep
end DelayedHopf
