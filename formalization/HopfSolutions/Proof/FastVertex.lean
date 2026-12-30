module

public import HopfSolutions.Proof.FastMixed

/-! Restricting the real-axis projection from the passage radius to the fast disk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Fast

open Tracks Passage Spectral
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s t T A M D : ℝ}
variable {z c : ℂ} {I : Set ℝ} {i : Channel} {X : Space} {m d : ℕ} {n : ℤ}
variable {J P Q : Jet} {U V W : ℝ → Jet} {p q : ℤ → ℝ}
variable {F : System}

open Completion Emission
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀} {u₀ : Trajectory}

lemma narrow_control (hm : d ≤ m) (hr : r ∈ Icc 0 R) (hp : Control m R freq P A) :
    Control d r freq P A := by
  intro i S
  apply le_trans _ (hp i S)
  refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
    ((pnorm_mono _ _ hr.1 hr.2).trans ?_) (freq_pos n).le
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hm))
    (fun k _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg (hr.1.trans hr.2) _))

lemma width_eta (he : η ∈ Ioc 0 1) : width η ≤ η := by
  rw [width_eq he.1]
  exact mul_le_of_le_one_right he.1.le (Real.rpow_le_one he.1.le he.2 (by norm_num))

def projection (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (Φ : ℂ → Jet) :=
  truncate (smallDegree η) (Φ (tip a b η χ X))

lemma endpoint (hx : X ∈ sublevel a η b.g₀) :
    (frame a b η χ X).right = tip a b η χ X := by
  simp [frame,hx,tip]

lemma contains (e : Analysis d₀ b B η χ X u₀) (hx : X ∈ sublevel a η b.g₀) :
    tip a b η χ X ∈ Icc (frame a b η χ X).left (frame a b η χ X).right := by
  rw [← endpoint hx]
  exact ⟨e.run.shape.ordered.le,le_rfl⟩

lemma projected (e : Analysis d₀ b B η χ X u₀) (hx : X ∈ sublevel a η b.g₀)
    (hm : smallDegree η ≤ bigDegree b η) (hr : r ∈ Icc 0 η) :
    Budget (smallDegree η) r (physicalCost d₀.ρ d₀.K * √η) (projection a b η χ X e.U) := by
  have ht := contains e hx
  have hd := e.run.data.room
  have hw := hr.2.trans ((le_mul_of_one_le_left hd.ep.le hd.Rgt.le).trans
    (rad_lower _ hd.Rpos hd.ep hd.spare ht.2))
  have hp := e.run.on_axis le_rfl ht
  exact cut_control hr.1 (narrow_control hm ⟨hr.1,hw⟩ (control (hr.1.trans hw) hp))

lemma projection_eq (e : Analysis d₀ b B η χ X u₀) (hx : X ∈ sublevel a η b.g₀)
    {G : Trace} {Φ : ℂ → Jet} (hu : Transport a b η χ X u₀ G Φ) :
    projection a b η χ X Φ = projection a b η χ X e.U := by
  unfold projection
  rw [e.agrees hx hu (axis e.run.shape.valid (contains e hx))]

end Fast
end DelayedHopf
