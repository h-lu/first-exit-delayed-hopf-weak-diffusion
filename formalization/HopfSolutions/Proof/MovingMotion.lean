module

public import HopfSolutions.Proof.MovingSystem

/-! The velocity of every continued Taylor coefficient and analytic dependence on the center. -/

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
namespace View
variable (q : View a η χ W V X z p t R J σ s r K)
include q

lemma nearby : ∃ σ', ∀ᶠ w in 𝓝 t, View a η χ W V X z p w R J σ' s r K := by
  obtain ⟨σ',h₁,h₂⟩ := exists_between q.bend.time
  refine ⟨σ',?_⟩
  filter_upwards [ball_mem_nhds t (sub_pos.mpr h₂)] with w hw
  refine ⟨⟨q.valid,q.continued,q.pos,fun u hu => q.pieces _ ?_⟩,
    ⟨q.bend.toShift,q.bend.width,q.bend.room,h₁⟩,q.inside⟩
  rw [mem_ball] at hw hu ⊢
  linarith [dist_triangle u w t]

lemma differentiate (i j d) :
    HasDerivAt (fun w => Moving.field a η χ W V X z p w i j d)
      (Moving.velocity a η χ W V X z p t i j d) t := by
  obtain ⟨_,h⟩ := q.nearby
  refine coefficient_at (u := fun t y => profile a η χ W V X z p t y i j)
    (v := fun t y => slope a η χ W V X z p t y i j) (C := K/Real.sqrt r) q.bend.width ?_ d
  filter_upwards [h] with w hw
  exact ⟨hw.values i j,fun _ hy => ⟨hw.rate_at (hy.trans (half_le_self q.bend.width.le)) i j,
    hw.speeds_an (hy.trans_lt (half_lt_self q.bend.width)) i j⟩⟩

lemma analytic (i j d) : AnalyticAt ℂ (fun w => Moving.field a η χ W V X w p t i j d) z :=
  (q.bend.family (q.field i j)).coeff d _ (mem_ball_zero_iff.mpr q.inside)

lemma conjugate : View a η χ W V X (conj z) p t R J σ s r K :=
  ⟨q.toBody,q.bend,by simpa using q.inside⟩

lemma at_zero (i j) :
    Moving.field a η χ W V X z p t i j 0 = ext (travel (clock a η X) (basic a η χ W V X p i j) t) z := by
  rw [Moving.field,seriesOf,coef_zero,profile,turn,Complex.ofReal_zero,add_zero,add_sub_cancel_right]

end View

end Moving
end DelayedHopf
