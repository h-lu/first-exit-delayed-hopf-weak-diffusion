module

public import HopfSolutions.Proof.Iteration

/-! A uniform small algebra and the nonlinear correction estimate on the whole early sector. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Iteration


open Contour Cells
variable {a : Data} {η b e C r M : ℝ} {u : Trace} {β z : ℂ}

structure Early (a : Data) (η b e C : ℝ) : Prop where
  small : η ∈ Ioc 0 1
  pos : 0 < C
  start : -a.T ≤ e
  site : 0 < N a η
  apex : Apex a b
  budget : Budgets a η b C
  left : ∀ z ∈ wedge a b e, F a η b z ≤ η^2

def Ball (a : Data) (η b e r M : ℝ) (u : Trace) : Prop :=
  ∀ z ∈ wedge a b e, ∀ j, ‖u z j‖ ≤ M*Cells.envelope a η b r z j

lemma Ball.coarse (ha : a.Valid) (h : Early a η b e C)
    (hr : r ∈ Icc 0 (a.σ/2)) (hm : 0 ≤ M) (hu : Ball a η b e r M u) :
    Bound (wedge a b e) (E a η r) (M*(mix a+1)*η^2) u := by
  intro z hz j
  have hv := E_pos a η r j
  have hb := (source_mixed ha h.site hr).bound j
  apply (hu z hz j).trans
  rw [envelope_eq,P,mul_assoc M (mix a+1),mul_assoc M]
  apply mul_le_mul_of_nonneg_left _ hm
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg η),
    mul_le_mul_of_nonneg_right (h.left z hz) hv.le]

lemma Ball.cubic (ha : a.Valid) (h : Early a η b e C)
    (hr : r ∈ Icc 0 (a.σ/2)) (hm : 0 ≤ M) (hu : Ball a η b e r M u)
    (hβ : ‖β‖ ≤ 2) (hz : z ∈ wedge a b e) (j : ℤ) :
    ‖Cells.forcing β u j z‖ ≤ 2*mixCost (mix a)^2*M^3*η^4*Cells.envelope a η b r z j := by
  have hv := hu _ (wedge_reflect hz)
  rw [envelope_conj] at hv
  rw [show η^4 = (η^2)^2 by ring]
  exact (source_mixed ha h.site hr).reaction (sq_nonneg η) (F_pos h.small.1 ..).le
    (h.left z hz) hm hβ (hu z hz) hv j

def nonlinCost (a : Data) (M C : ℝ) :=
  2*(2*mixCost (mix a)^2*M^3)*C*(mix a+1)

lemma cost_pos (a : Data) (hm : 0 < M) (hc : 0 < C) : 0 < nonlinCost a M C := by
  have := mix_pos a
  have := mixCost_pos (mix_pos a)
  unfold nonlinCost
  positivity

lemma Ball.correct (ha : a.Valid) (h : Early a η b e C)
    (hr : r ∈ Icc 0 (a.σ/2)) (hm : 0 ≤ M) (hu : Ball a η b e r M u)
    (hf : Regular (wedge a b e) u) (hβ : ‖β‖ ≤ 2) :
    Ball a η b e r (nonlinCost a M C*η) (response a η β u) := by
  intro z hz j
  have hη := h.small.1
  have hk := mix_pos a
  have hc := h.pos
  have hv := E_pos a η r j
  have hs := envelope_pos hη a b r z j
  let X := 2*mixCost (mix a)^2*M^3
  have hx : 0 ≤ X := by unfold X; positivity
  have hg := hf.reaction (compact ha h.apex e) (fun _ h => wedge_reflect h)
    (E_cover h.site hr.1) (hu.coarse ha h hr hm) (by positivity) β j
  have hh (w : ℂ) (hw : w ∈ wedge a b e) :
      ‖Cells.forcing β u j w‖ ≤ X*η^4*P a η j+ X*η^4*E a η r j*F a η b w := by
    apply (hu.cubic ha h hr hm hβ hw j).trans_eq
    rw [envelope_eq]; unfold X; ring
  have h₁ := J_bound ha h.apex h.start h.budget hz hg (by positivity) (by positivity) hh
  rw [response,J_norm_scaled hη,div_le_iff₀ (eps_pos hη)]
  apply h₁.trans
  have h₂ : F a η b z * E a η r j ≤ Cells.envelope a η b r z j :=
    le_add_of_nonneg_left (P_pos hη ..).le
  have h₃ := mul_le_mul_of_nonneg_left (packet_le ha hη h.site hr b z j)
    (show 0 ≤ X*C*η^6 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ X*C*η^5 by positivity)
  have h₅ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hη.le h.small.2
    (by decide : 5 ≤ 6)) (show 0 ≤ X*C*mix a*Cells.envelope a η b r z j by positivity)
  change _ ≤ 2*X*C*(mix a+1)*η*Cells.envelope a η b r z j*eps η
  unfold eps
  linarith only [h₃,h₄,h₅]

end Iteration
end DelayedHopf
