module

public import HopfSolutions.Proof.FinishData

/-! The constants in the order prescribed by the passage law. -/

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

namespace UniformData
variable (d₀ : UniformData a χ₀ h₀ g₀)

def clearance (c r k : ℝ) :=
  let b : Setup := ⟨h₀,g₀,c,r,k,1,1⟩
  max 2 (max d₀.minimum (max (room a r d₀.κ)
    (required a b χ₀ d₀.ρ d₀.C d₀.K d₀.L d₀.H)))

def bound (b : Setup) := finalCost a b χ₀ d₀.ρ d₀.C d₀.K d₀.L d₀.H

structure Fits (B : ℝ) (b : Setup) : Prop where
  h : b.h₀ = h₀
  g : b.g₀ = g₀
  degree : Completion.degree a χ₀ B ≤ b.Cstar
  radius : Completion.radius a b.Cstar d₀.H ≤ b.Rstar
  slope : b.κ ∈ Ioc 0 (Completion.slope a d₀.R d₀.κ)
  gap : d₀.clearance b.Cstar b.Rstar b.κ ≤ b.Kstar

lemma bound_pos (b : Setup) : 0 < d₀.bound b :=
  final_pos a b χ₀ d₀.C d₀.L d₀.H d₀.cutoff.pos d₀.levels.Kpos

lemma clearance_gt (c r k : ℝ) : 1 < d₀.clearance c r k :=
  lt_max_of_lt_left (by norm_num)

namespace Fits
variable {d₀ : UniformData a χ₀ h₀ g₀} (fit : d₀.Fits B b)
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
lemma limit : b.κ ∈ Ioc 0 (spatialRoom a d₀.R) :=
  ⟨fit.slope.1,(le_min_iff.mp fit.slope.2).1⟩
lemma size : Atlas.Size a b.h₀ d₀.ρ := by rw [fit.h]; exact d₀.cutoff

lemma spare (hs : Shape a b η d₀.D F) (ht : t ∈ triangle a F.left F.right) :
    8*F.rad b η t.re ≤ d₀.κ*F.dist a t :=
  available hs fit.Rpos d₀.levels.disk fit.slope fit.space ht
end Fits
end UniformData

end Completion
end DelayedHopf
