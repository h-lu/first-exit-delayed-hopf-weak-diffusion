module

public import HopfSolutions.Proof.SweepGlobal

/-! Continuity and recovery of both parity budgets for the displaced system. -/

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

namespace Construction
variable (h : Construction a b η χ χ₀ B X ξ F G U V)
include h
lemma major :
    ∃ p : ℤ → ℝ, Summable p ∧ ∀ n z, z ∈ triangle a F.left F.right →
      ‖jetMass (bigDegree b η) (F.rad b η z.re) (U z) n‖ ≤ p n := by
  obtain ⟨M,_,hm⟩ := h.sol.decay
  refine ⟨_,Cells.sqTail_sum.mul_left (2*M*(∑ d ∈ Finset.range (bigDegree b η + 1),
    F.rad b η F.left ^d)),?_⟩
  intro n z hz
  have hr := h.room.radius_pos F hz.2.1
  rw [Real.norm_of_nonneg (jet_nonneg hr.le _ _ _)]
  exact jet_major ⟨hr.le,(le_add_of_nonneg_right (mul_nonneg
    (mul_pos h.room.Rpos h.room.ep).le (sub_nonneg.mpr hz.1))).trans
      (rad_drop F b η h.room.spare hz.1)⟩ (hm z hz) _ _

lemma coordinate (n : ℤ) : ContinuousOn (fun z =>
    jetMass (bigDegree b η) (F.rad b η z.re) (U z) n) (triangle a F.left F.right) := by
  unfold jetMass
  have hr : ContinuousOn (fun z : ℂ => F.rad b η z.re) (triangle a F.left F.right) :=
    ((rad_cont F b η).comp Complex.continuous_re).continuousOn
  have hc (d : ℕ) : ContinuousOn (fun z =>
      (‖U z .direct n d‖+‖U z .reflected n d‖)*F.rad b η z.re ^ d)
      (triangle a F.left F.right) :=
    ((h.sol.solution.good.cont .direct n d).norm.add
      (h.sol.solution.good.cont .reflected n d).norm).mul (hr.pow d)
  exact (continuousOn_const (c := 1+|(n:ℝ)|)).mul
    (continuousOn_finsetSum (Finset.range (bigDegree b η+1)) (fun d _ => hc d))
end Construction

namespace Measurements
variable (h : Construction a b η χ χ₀ B X ξ F G U V)
include h

lemma continuous (q : Bool) :
    ContinuousOn (sumPart b η F U q) (triangle a F.left F.right) := by
  obtain ⟨l,hl,hm⟩ := h.major
  apply real_series (f := fun z => jetMass (bigDegree b η) (F.rad b η z.re) (part q η (U z))) _
    (hl.mul_left ‖(scale η q)⁻¹‖) (fun n z hz => mass_major (hm n z hz) _ _)
  intro n
  simp only [mass_identity]
  exact continuousOn_const.mul (h.coordinate n)

lemma cont (hs : Shape a b η D F) (K : ℝ) :
    ContinuousOn (gauge a b η K F U) (triangle a F.left F.right) := by
  have hh := ((dist_cont a F).continuousOn.sqrt).inv₀
    (fun z hz => (Real.sqrt_pos.mpr (hs.dist_pos hz)).ne')
  exact ((continuous h true).sub (continuousOn_const.mul hh)).sup
    ((continuous h false).sub continuousOn_const)

lemma recover (hz : z ∈ triangle a F.left F.right) (q : Bool)
    (ht : sumPart b η F U q z ≤ M) :
    Mass (bigDegree b η) (F.rad b η z.re) (part q η (U z)) M := by
  obtain ⟨l,hl,hm⟩ := h.major
  have hp := (h.room.radius_pos F hz.2.1).le
  exact ⟨part_lines (h.sol.solution.good.lines hz) η q,
    control hp ⟨short_iff.mp (part_short (h.sol.solution.short z hz) η q),
      (hl.mul_left ‖(scale η q)⁻¹‖).of_norm_bounded (fun n => mass_major (hm n z hz) _ _),ht⟩⟩

lemma budget (hz : z ∈ triangle a F.left F.right) (hr : Range η (F.dist a z))
    (hk : 1 ≤ K) (hg : gauge a b η K F U z ≤ 0) :
    Budget η (F.dist a z) (bigDegree b η) (F.rad b η z.re) K (U z) :=
  ⟨hr,h.room.radius_pos _ hz.2.1,hk,
    recover h hz true (sub_nonpos.mp (max_le_iff.mp hg).1),
    recover h hz false (sub_nonpos.mp (max_le_iff.mp hg).2)⟩
end Measurements

end Sweep
end DelayedHopf
