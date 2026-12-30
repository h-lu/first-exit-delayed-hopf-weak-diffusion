module

public import HopfSolutions.Proof.SweepScales

/-! Mixed contraction and η³ residual estimate at a shifted complex vertex. -/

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
namespace Family
variable (f₀ : Family d₀ b η χ B X u₀ A W v)
local notation "F₀" => (frame a b η χ X)
include f₀

open Fast Metric

lemma vertex_bound (hz : ‖ξ‖ < d₀.s) :
    ‖vertex a b η χ X ξ‖ ≤ heightBound a d₀.D := by
  apply (norm_add_le ..).trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add (f₀.board.shape.real_bound f₀.contains)
    (le_min_iff.mp (d₀.displaced f₀.board hz)).1

variable (h : Scales d₀ b D η)
include h

omit f₀ in
lemma supply (hz : ‖ξ‖ < d₀.s) (X : Space) (i : Channel) :
    pnorm (smallDegree η) (width η) (Modulated.supply a X ξ i) ≤ Fast.forcingCost a :=
  Modulated.supply_size h.env.valid (hz.le.trans d₀.small)
    ⟨(width_pos h.env.small.1).le,h.space⟩ X i _

lemma small (hz : ‖ξ‖ < d₀.s) :
    Small (fast a b η χ X ξ) (smallDegree η) (width η) (terminal η)
      (heatCost a) (rateCost a D*√η) (cubicCost χ₀) (η^2*Fast.forcingCost a)
      (b.ball/2*√η) (Fast.projection a b η χ X (f₀.U ξ)) := by
  have hc := (f₀.slice hz).phase
  have hr := width_pos h.env.small.1
  have hh := h.env.admissible (f₀.vertex_bound hz) hc hr h.mesh
    (Fast.forcing_pos h.env.valid).le (supply h hz X)
  have hi := f₀.projected hz h.proj ⟨hr.le,width_eta h.env.small⟩
  exact ⟨hh,fun i => (hi.bound i).le (by
    linarith only [mul_le_mul_of_nonneg_right h.size (Real.sqrt_nonneg η)]),h.force,h.shrink⟩

lemma mixed_error (hz : ‖ξ‖ < d₀.s) (i : Channel) :
    pnorm (smallDegree η) (width η) (Fast.residual a η (Modulated.supply a X ξ)
      (fastSolution a b η χ X ξ (f₀.U ξ) 0) i) ≤ mixCost d₀ b D * η^3 := by
  have hs := f₀.small h hz
  have hr := width_pos h.env.small.1
  have hh := supply h hz X
  have he := f₀.projected_even hz h.proj ⟨hr.le,width_eta h.env.small⟩
  have hc := (f₀.slice hz).phase
  refine residual_bound h.env (f₀.vertex_bound hz) hr h.mesh hc h.time (Fast.forcing_pos h.env.valid).le
    hh hs.path ?_ hs.solves i
  exact fun _ ht => even_bound h.env.valid h.env.normal hs hh he ht

end Family

end Sweep
end DelayedHopf
