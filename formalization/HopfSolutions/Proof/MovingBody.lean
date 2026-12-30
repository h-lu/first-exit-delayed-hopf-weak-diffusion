module

public import HopfSolutions.Proof.MobileUniform

/-! Evaluation at a translated time, with the derivative and both polynomial terms continued on the same disk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Moving

open Mobile Taylor Metric Passage Atlas Branch Carrier DelayedHopf.Field
variable {a : Data} {b : Setup} {η χ χ₀ B K M A C H s r R x y ε δ κ ρ σ J L : ℝ}
variable {z w c t : ℂ} {φ ψ : ℂ → ℂ} {f g T : ℝ → ℂ} {u v : ℂ → ℝ → ℂ}
variable {S : Set ℂ} {m n d : ℕ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {W₀ : Waves} {W : Space → Factors} {V : Quad} {F₀ : Frame}
variable {U : ℝ → Quad} {P Q E : Packet}
def cubicCost (a : Data) (χ B : ℝ) (i : Channel) :=
  ‖i.coeff a.lam‖*B + ‖i.coeff (beta χ)‖*B*(B*B + ‖(2:ℂ)‖*(B*B))

lemma cubic_disk (hu : ∀ i j, Disk R B (fun x => U x i j)) (a : Data) (χ : ℝ) (i j) :
    Disk R (cubicCost a χ B i) (fun x => F a χ (U x) i j) := by
  have hp (i j) : Disk R (B*B) (fun x => pair (U x) i j) := (hu i j).mul (hu i.other j)
  exact ((hu i j).scale _).sub (((hu i j).scale _).mul ((hp i j).add ((hp i j.other).scale _)))

def basic (a : Data) (η χ : ℝ) (W : Space → Factors) (V : Quad)
    (X : Space) (p : Patch) (i : Channel) (j : Side) (t : ℂ) (x : ℝ) :=
  model a η χ W V (X+(x:Space)) t p i j

def rate (a : Data) (η χ : ℝ) (W : Space → Factors) (V : Quad)
    (X : Space) (p : Patch) (i : Channel) (j : Side) (t : ℂ) (x : ℝ) :=
  speed a η χ W V (X+(x:Space)) t p i j

def error (a : Data) (η χ : ℝ) (W : Space → Factors) (V : Quad)
    (X : Space) (p : Patch) (i : Channel) (j : Side) (t : ℂ) (x : ℝ) :=
  rest a η χ W V (X+(x:Space)) t p i j

structure Body (a : Data) (η χ : ℝ) (W : Space → Factors) (V : Quad)
    (X : Space) (p : Patch) (t : ℂ) (R σ r K : ℝ) : Prop where
  valid : a.Valid
  continued : ∃ A, ContinuedFamily a η χ A W
  pos : 0 < R
  pieces : ∀ w ∈ ball t σ, Piece a η χ W V X p w R r K

namespace Body
variable (q : Body a η χ W V X p t R σ r K)
include q

lemma deriv (hw : w ∈ ball t σ) (hx : |x| ≤ R) (i j) :
    HasDerivAt (fun s => travel (clock a η X) (basic a η χ W V X p i j) s x)
      (travel (clock a η X) (rate a η χ W V X p i j) w x) w := by
  obtain ⟨_,hW⟩ := q.continued
  exact (speed_exact q.valid hW ((q.pieces w hw).domain _ hx) V i j).comp_add_const _

lemma field (i j) : Family (ball t σ) R (K/Real.sqrt r)
    (travel (clock a η X) (basic a η χ W V X p i j)) :=
  ⟨q.pos,isOpen_ball,fun w hw => (q.pieces w hw).size i j,
    fun _ hx _ hw => (q.deriv hw hx i j).differentiableAt.differentiableWithinAt⟩

lemma speeds (i j) : ∃ D, Family (ball t σ) R D
    (travel (clock a η X) (rate a η χ W V X p i j)) := by
  let B := K/Real.sqrt r
  refine ⟨K*η/r^2/Real.sqrt r * weight η r + ‖(η:ℂ)‖*price a |χ| B + cubicCost a χ B i,
    q.pos,isOpen_ball,?_,?_⟩
  · intro w hw
    let U (x : ℝ) := model a η χ W V (X+(x:Space)) (w+clock a η X x) p
    have hu (i j) : Disk R B (fun x => U x i j) := (q.pieces w hw).size i j
    apply (((q.pieces w hw).residual i j).add
      ((quintic (a := a) (χ := χ) le_rfl hu i j).scale (η:ℂ)) |>.add (cubic_disk hu a χ i j)).congr
    intro x _
    simp only [rest,U,travel,rate,sub_add_cancel]
  intro x hx
  have hh := ((q.field i j).analytic x hx).analyticOnNhd isOpen_ball
  apply (hh.deriv.differentiableOn.congr ?_)
  intro w hw
  exact (q.deriv hw hx i j).deriv.symm

lemma residual (i j) : Family (ball t σ) R (K*η/r^2/Real.sqrt r * weight η r)
    (travel (clock a η X) (error a η χ W V X p i j)) := by
  refine ⟨q.pos,isOpen_ball,fun w hw => (q.pieces w hw).residual i j,?_⟩
  intro x hx
  obtain ⟨_,h⟩ := q.speeds i j
  have hm (i j) := (q.field i j).analytic x hx
  have hv := h.analytic x hx
  unfold travel basic at hm
  unfold travel rate at hv
  simp only [travel,error,rest,F,G,pair]
  fun_prop

end Body

end Moving
end DelayedHopf
