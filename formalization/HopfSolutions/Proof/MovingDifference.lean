module

public import HopfSolutions.Proof.MovingReference

/-! The two central comparison bounds persist under analytic continuation. -/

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
lemma ext_difference (hf : Disk R B f) (hg : Disk R C g)
    (h : Disk R K (fun x => f x-g x)) (hz : ‖z‖ < R) :
    ‖ext f z - ext g z‖ ≤ K := by
  have hR := (norm_nonneg _).trans_lt hz
  have he := ext_eq ((ext_an hf).sub (ext_an hg)) (f := fun x => f x-g x)
    (by filter_upwards [ext_germ hf hR,ext_germ hg hR] with x h₁ h₂; exact congrArg₂ (· - ·) h₁ h₂) hz
  rw [Pi.sub_apply] at he
  exact he ▸ (ext_data h hz).2

lemma centered (q : View a η χ W V X z p t R J σ s r K)
    (h : Core a η χ W V X p t R δ r K) (i j) :
    ‖profile a η χ W V X z p t 0 i j - axis a η χ X z t p i j‖ ≤ K/Real.sqrt r * weight η r := by
  have hz := q.inside.trans (half_lt_self q.pos)
  have ht : t ∈ ball t σ := mem_ball_self ((mul_pos q.bend.cost q.bend.width).trans q.bend.time)
  rw [profile,turn,Complex.ofReal_zero,add_zero,add_sub_cancel_right,axis]
  exact ext_difference ((q.field i j).disk _ ht) (h.cost i j) (h.lead i j) hz

lemma joined (q : View a η χ W V X z p t R J σ s r K)
    (q' : View a η χ W V X z .outer t R J σ s r K) (h : Fit a η χ W V X p t R σ K)
    (i j) : Disk s (K*η) (fun y => profile a η χ W V X z p t y i j -
      profile a η χ W V X z .outer t y i j) := by
  let T := clock a η X
  let u := basic a η χ W V X p i j
  let v := basic a η χ W V X .outer i j
  refine ⟨fun w => turn T u t z w - turn T v t z w,fun w hw => ⟨?_,?_⟩,fun _ _ => rfl⟩
  · exact (q.bend.along (q.field i j) (φ := fun _ => z) (ψ := id)
      analyticAt_const analyticAt_id q.inside hw).sub
      (q.bend.along (q'.field i j) (φ := fun _ => z) (ψ := id)
      analyticAt_const analyticAt_id q.inside hw)
  have ht := q.bend.inside t q.inside hw
  exact ext_difference ((q.field i j).disk _ ht) ((q'.field i j).disk _ ht)
    (h _ (by simpa only [dist_eq_norm] using (mem_ball.mp ht).le) i j) (q.bend.small q.inside hw)

end Moving
end DelayedHopf
