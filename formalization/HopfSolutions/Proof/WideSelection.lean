module

public import HopfSolutions.Proof.TransferBasis
public import HopfSolutions.Proof.RecenterEstimate

/-! Choose the common radius with the additional margin for recentering. -/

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

open Transfer Emission

theorem select_wide (ha : a.Valid) (hc : 0 < χ₀) (hb : 0 < B) :
    ∃ b, Recenter.Wide a b ∧ Nonempty (Selection a χ₀ B b) := by
  obtain ⟨h,g,hm,hm'⟩ := Transfer.margins ha
  obtain ⟨d⟩ := uniform_data hm hc
  obtain ⟨e⟩ := uniform_data hm' hc
  obtain ⟨f⟩ := settings hm hc
  obtain ⟨M,hM⟩ := Emission.available ha hm.lattice hc
  obtain ⟨N,hN⟩ := Emission.available ha hm'.lattice hc
  let c := Completion.degree a χ₀ B
  let r := max (2 * Growth.radiusFloor a c) <| max (Completion.radius a c f.H) <| max (Completion.radius a c d.H) (Completion.radius a c e.H)
  let k := min (Completion.slope a f.r f.κ) <| min (Completion.slope a d.R d.κ) (Completion.slope a e.R e.κ)
  let K := max (f.clearance c r k) <| max (max (d.clearance c r k) M) (max (e.clearance c r k) N)
  let A := max (8*physicalCost f.ρ f.K) <| max 1 (max (8*physicalCost d.ρ d.K) (8*physicalCost e.ρ e.K))
  let b : Setup := ⟨h,g,c,r,k,K,A⟩
  have hk : 0 < k := lt_min (Completion.slope_pos ha f.base.1 f.levels.disk) <|
    lt_min (Completion.slope_pos ha d.radius d.levels.disk)
    (Completion.slope_pos ha e.radius e.levels.disk)
  have h₁ : d.Fits B b := ⟨rfl,rfl,le_rfl,le_max_of_le_right (le_max_of_le_right (le_max_left ..)),
    ⟨hk,(min_le_right ..).trans (min_le_left ..)⟩,
    le_max_of_le_right (le_max_of_le_left (le_max_left ..))⟩
  have h₂ : e.Fits B (enlarge b) := ⟨rfl,rfl,le_rfl,le_max_of_le_right (le_max_of_le_right (le_max_right ..)),
    ⟨hk,(min_le_right ..).trans (min_le_right ..)⟩,
    le_max_of_le_right (le_max_of_le_right (le_max_left ..))⟩
  have h₃ : f.Fits B b := ⟨rfl,rfl,le_rfl,le_max_of_le_right (le_max_left ..),⟨hk,min_le_left ..⟩,le_max_left ..⟩
  let q : Transfer.Choice a χ₀ B b :=
    ⟨h,g,d,e,⟨h₁,hb,hM b rfl (le_max_of_le_right (le_max_of_le_left (le_max_right ..)))⟩,
      ⟨h₂,hb,hN _ rfl (le_max_of_le_right (le_max_of_le_right (le_max_right ..)))⟩,hc,
      lt_max_of_lt_right (lt_max_of_lt_left zero_lt_one),
      le_max_of_le_right (le_max_of_le_right (le_max_left ..)),
      le_max_of_le_right (le_max_of_le_right (le_max_right ..))⟩
  exact ⟨b,le_max_left ..,⟨q,f,h₃,le_max_left ..⟩⟩

end Sweep
namespace Transfer
variable {a : Data}

theorem wide_basis (ha : a.Valid) : ∃ (b : Setup) (χ₀ B : ℝ), Recenter.Wide a b ∧ Nonempty (Basis a b χ₀ B) := by
  obtain ⟨χ₀,hc,hv⟩ := Emission.phases ha
  obtain ⟨B,hb,he⟩ := Emission.accuracy ha χ₀
  obtain ⟨b,hw,⟨s⟩⟩ := Sweep.select_wide ha hc hb
  exact ⟨b,χ₀,B,hw,⟨ha,hv,he,s⟩⟩

end Transfer
end DelayedHopf

