module

public import HopfSolutions.Proof.EvenSize

/-! The even map contracts by one half in the weighted norm, uniformly in the diffusion parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {w h k : ℂ} {D x : ℝ} {a b : Fields}

lemma charge_zero (i : Side) : charge 0 0 i = 0 := by cases i <;> rfl
lemma source_zero (d : Bool) (w : ℂ) (i : Side) (x : ℝ) :
    source d w 0 0 i x = 0 := by simp [source,charge_zero]

lemma drive_sub (d : Bool) (hw : w ∈ zone) (h k : ℂ)
    (ha : ContinuousOn a Span) (hb : ContinuousOn b Span) (i : Side) (hx : x ∈ Span) :
    drive d w h k a i x - drive d w h k b i x = drive d w 0 0 (a-b) i x := by
  simp only [drive,component_sub,source_zero,zero_add,← history_sub d hw _ _
    (component_input ha _) (component_input hb _) hx,smul_sub]
  abel

lemma G_sub (hw : w ∈ zone) (h k : ℂ)
    (ha : ContinuousOn a Span) (hb : ContinuousOn b Span) (hx : x ∈ Span) :
    G w h k a x - G w h k b x = G w 0 0 (a-b) x := by
  simp only [G,add_apply,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,smul_sub,
    map_add,map_sub,← drive_sub true hw h k ha hb .plus hx,sub_apply]
  abel

lemma next_sub (hw : w ∈ zone) (h k : ℂ) (ha : ContinuousOn a Span)
    (hb : ContinuousOn b Span) (hx : x ∈ Span) :
    next w h k a x-next w h k b x = next w 0 0 (a-b) x := by
  have hg : integrate (G w h k a) x - integrate (G w h k b) x =
      integrate (G w 0 0 (a-b)) x := by
    rw [integrate_sub hx (G_cont hw h k ha) (G_cont hw h k hb)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.1]
    exact fun t ht => congrArg (gWeight t • ·) (G_sub hw h k ha hb ⟨ht.1,ht.2.trans hx.2⟩)
  apply Prod.ext
  · dsimp only [next,Prod.fst_sub]
    rw [← hg,show init 0 0 = 0 by simp [init]]
    abel
  apply Prod.ext <;>
    simp only [next,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,← drive_sub false hw h k ha hb _ hx,
      map_sub,smul_sub] <;> abel

lemma contract (hw : w ∈ zone) (h k : ℂ) (ha : ContinuousOn a Span)
    (hb : ContinuousOn b Span) (hD : 0 ≤ D) (s : Size D (a-b)) :
    Size (0.5*D) (next w h k a-next w h k b) := by
  have he := s.next_size hD hw (show Budget 0 0 0 by simp [Budget])
  rw [mul_zero,zero_add] at he
  intro x hx
  rw [Pi.sub_apply,next_sub hw h k ha hb hx]
  exact he x hx

lemma size_zero : Size 0 0 := by intro x _; simp
lemma size_mono (s : Size D a) {C : ℝ} (h : D ≤ C) : Size C a :=
  fun x hx => (s x hx).trans (mul_le_mul_of_nonneg_right h (W_pos x).le)
lemma size_sub (s : Size D a) (t : Size D b) : Size (2*D) (a-b) := by
  intro x hx
  rw [Pi.sub_apply]
  exact (norm_sub_le ..).trans ((add_le_add (s x hx) (t x hx)).trans_eq (by ring))

end EvenFlow
end DelayedHopf
