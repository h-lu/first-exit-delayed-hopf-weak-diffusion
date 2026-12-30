module

public import HopfSolutions.Proof.MovingBody

/-! The continued displacement profile solves the physical model with the continued defect. -/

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
open Mobile.Bend
variable {D : ℝ}
def profile (a : Data) (η χ : ℝ) (W : Space → Factors) (V : Quad) (X : Space)
    (z : ℂ) (p : Patch) (t : ℂ) (y : ℝ) : Quad :=
  fun i j => turn (clock a η X) (basic a η χ W V X p i j) t z y

def slope (a : Data) (η χ : ℝ) (W : Space → Factors) (V : Quad) (X : Space)
    (z : ℂ) (p : Patch) (t : ℂ) (y : ℝ) : Quad :=
  fun i j => turn (clock a η X) (rate a η χ W V X p i j) t z y

def remainder (a : Data) (η χ : ℝ) (W : Space → Factors) (V : Quad) (X : Space)
    (z : ℂ) (p : Patch) (t : ℂ) (y : ℝ) : Quad :=
  fun i j => turn (clock a η X) (error a η χ W V X p i j) t z y

structure View (a : Data) (η χ : ℝ) (W : Space → Factors) (V : Quad) (X : Space)
    (z : ℂ) (p : Patch) (t : ℂ) (R J σ s r K : ℝ) : Prop extends Body a η χ W V X p t R σ r K where
  bend : Bend (clock a η X) R J σ s
  inside : ‖z‖ < R/2

namespace View
variable (q : View a η χ W V X z p t R J σ s r K)
include q

lemma values (i j) :
    Disk s (K/Real.sqrt r) (fun y => profile a η χ W V X z p t y i j) :=
  (q.bend.family (q.field i j)).disk _ (mem_ball_zero_iff.mpr q.inside)

lemma costs (i j) : Disk s (K*η/r^2/Real.sqrt r * weight η r)
    (fun y => remainder a η χ W V X z p t y i j) :=
  (q.bend.family (q.residual i j)).disk _ (mem_ball_zero_iff.mpr q.inside)

lemma speeds_an (hy : |y| < s) (i j) :
    AnalyticAt ℝ (fun y => slope a η χ W V X z p t y i j) y := by
  obtain ⟨_,hd⟩ := q.speeds i j
  exact ((q.bend.family hd).disk _ (mem_ball_zero_iff.mpr q.inside)).analytic hy

lemma physical (hy : |y| ≤ s) (hx : |x| < R/2) :
    profile a η χ W V X x p t y = model a η χ W V (X+(x:Space)+(y:Space)) (t+clock a η X x) p ∧
    slope a η χ W V X x p t y = speed a η χ W V (X+(x:Space)+(y:Space)) (t+clock a η X x) p ∧
    remainder a η χ W V X x p t y = rest a η χ W V (X+(x:Space)+(y:Space)) (t+clock a η X x) p := by
  refine ⟨?_,?_,?_⟩ <;> funext i j
  · rw [profile,q.bend.actual (q.field i j) hx hy,row,basic,AddCircle.coe_add,add_assoc]
  · obtain ⟨_,hd⟩ := q.speeds i j
    rw [slope,q.bend.actual hd hx hy,row,rate,AddCircle.coe_add,add_assoc]
  rw [remainder,q.bend.actual (q.residual i j) hx hy,row,error,AddCircle.coe_add,add_assoc]

lemma formula (hy : |y| ≤ s) (i j) :
    let u := profile a η χ W V X z p t y
    remainder a η χ W V X z p t y i j =
      slope a η χ W V X z p t y i j - F a χ u i j - η*G a χ u i j := by
  let u (w : ℂ) := profile a η χ W V X w p t y
  let l (w : ℂ) := slope a η χ W V X w p t y i j
  let e (w : ℂ) := remainder a η χ W V X w p t y i j
  change e z = l z - F a χ (u z) i j - η*G a χ (u z) i j
  have hy' : ‖(y:ℂ)‖ ≤ s := by simpa
  obtain ⟨_,hd⟩ := q.speeds i j
  refine on_disk (φ := e) (ψ := fun w => l w - F a χ (u w) i j - η*G a χ (u w) i j) ?_ ?_ ?_ q.inside
  · exact fun _ hw => q.bend.along (q.residual i j) (φ := id) (ψ := fun _ => (y:ℂ))
      analyticAt_id analyticAt_const (mem_ball_zero_iff.mp hw) hy'
  · intro w hw
    have hl : AnalyticAt ℂ l w := q.bend.along hd (φ := id) (ψ := fun _ => (y:ℂ))
      analyticAt_id analyticAt_const (mem_ball_zero_iff.mp hw) hy'
    have hu (i j) : AnalyticAt ℂ (fun w => u w i j) w := q.bend.along (q.field i j)
      (φ := id) (ψ := fun _ => (y:ℂ)) analyticAt_id analyticAt_const (mem_ball_zero_iff.mp hw) hy'
    unfold F G pair
    fun_prop
  filter_upwards [ball_mem_nhds (0:ℝ) (half_pos q.pos)] with x hx
  obtain ⟨h₁,h₂,h₃⟩ := q.physical hy (by simpa using mem_ball_zero_iff.mp hx : |x| < R/2)
  dsimp only [e,l,u]
  rw [h₁,h₂,h₃]
  rfl

end View

end Moving
end DelayedHopf
