module

public import HopfSolutions.Proof.SweepSettings

/-! Setup inequalities and invariant bounds under complex displacements. -/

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

namespace Settings
variable (d₀ : Settings a χ₀ h₀ g₀)

def clearance (c r k : ℝ) :=
  let b : Setup := ⟨h₀,g₀,c,r,k,1,1⟩
  max 2 (max d₀.minimum (max (room a r d₀.κ)
    (required a b χ₀ d₀.ρ d₀.C d₀.K d₀.L d₀.H)))

structure Fits (B : ℝ) (b : Setup) : Prop where
  h : b.h₀ = h₀
  g : b.g₀ = g₀
  degree : Completion.degree a χ₀ B ≤ b.Cstar
  radius : Completion.radius a b.Cstar d₀.H ≤ b.Rstar
  slope : b.κ ∈ Ioc 0 (Completion.slope a d₀.r d₀.κ)
  gap : d₀.clearance b.Cstar b.Rstar b.κ ≤ b.Kstar

lemma clearance_gt (c r k : ℝ) : 1 < d₀.clearance c r k :=
  lt_max_of_lt_left (by norm_num)

lemma small : d₀.s ≤ a.σ/4 := by linarith [d₀.base.1,d₀.base.2,d₀.width]
lemma inside : d₀.s ≤ d₀.R/2/2 := by linarith [d₀.base.1,d₀.half,d₀.width]

abbrev SectionBoard (b : Setup) (η χ : ℝ) (X : Space) (F : Frame)
    (A : Waves) (W : Space → Factors) (v : Quad) (G : Trace) (J₀ : DiskFlow.Pair)
    (u₀ : Trajectory) :=
  Board a b η χ X F A W v G J₀ u₀ d₀.D d₀.ρ d₀.reach d₀.rate d₀.σ d₀.κ d₀.C d₀.w d₀.R d₀.M d₀.s

lemma displaced (h : d₀.SectionBoard b η χ X F A W v G J₀ u₀) (hz : ‖ξ‖ < d₀.s) :
    ‖delta a η X ξ‖ ≤ min 1 (g₀/2) :=
  (delta_bound h.shift ((hz.le.trans d₀.lift).trans (half_le_self h.shift.pos.le))).trans
    ((mul_le_mul_of_nonneg_left hz.le h.shift.cost.le).trans (le_min_iff.mp d₀.move).2)

namespace Fits
variable {d₀ : Settings a χ₀ h₀ g₀} (fit : d₀.Fits B b)
include fit

lemma room : 1 < b.Kstar := (d₀.clearance_gt ..).trans_le fit.gap
lemma minimum : d₀.minimum ≤ b.Kstar := (max_le_iff.mp (max_le_iff.mp fit.gap).2).1
lemma space : Completion.room a b.Rstar d₀.κ ≤ b.Kstar :=
  (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp fit.gap).2).2).1
lemma sufficient : required a b χ₀ d₀.ρ d₀.C d₀.K d₀.L d₀.H ≤ b.Kstar := by
  have hh := (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp fit.gap).2).2).2
  exact hh

lemma Rpos : 0 < b.Rstar :=
  zero_lt_one.trans ((radius_gt ..).trans_le fit.radius)
lemma limit : b.κ ∈ Ioc 0 (spatialRoom a d₀.r) :=
  ⟨fit.slope.1,(le_min_iff.mp fit.slope.2).1⟩
lemma size : Atlas.Size a b.h₀ d₀.ρ := by rw [fit.h]; exact d₀.cutoff

lemma spare (hs : Shape a b η d₀.D F) (ht : t ∈ triangle a F.left F.right) :
    8*F.rad b η t.re ≤ d₀.κ*F.dist a t :=
  available hs fit.Rpos d₀.levels.disk fit.slope fit.space ht
end Fits
end Settings

end Sweep
end DelayedHopf
