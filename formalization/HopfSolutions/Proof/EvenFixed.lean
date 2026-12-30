module

public import HopfSolutions.Proof.EvenSolution

/-! Fixed point identities and the nonsingular even equations in hatted variables. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


structure Fixed (w h k : ℂ) (a : Fields) : Prop where
  zone : w ∈ Arc.zone
  cont : ContinuousOn a Span
  shapes : Shapes a
  eqn : ∀ x ∈ Span, a x = next w h k a x

variable {w h k : ℂ} {a : Fields} {x : ℝ} {n : ℤ}

lemma sol_fixed (hw : w ∈ zone) (h k : ℂ) : Fixed w h k (sol h k w) :=
  ⟨hw,sol_cont hw h k,sol_shapes hw h k,fun _ hx => sol_eq hw h k hx⟩

lemma Fixed.y (s : Fixed w h k a) (hx : x ∈ Span) :
    (a x).1 = init h k - integrate (G w h k a) x :=
  congrArg Prod.fst (s.eqn x hx)
lemma Fixed.u (s : Fixed w h k a) (hx : x ∈ Span) :
    (a x).2.1 = R (drive false w h k a .plus x - (x:ℂ) • (a x).2.1) :=
  congrArg (fun y => y.2.1) (s.eqn x hx)
lemma Fixed.v (s : Fixed w h k a) (hx : x ∈ Span) :
    (a x).2.2 = centerFac w x • center (drive false w h k a .minus x) +
      w • R (drive false w h k a .minus x - (x:ℂ) • (a x).2.2) :=
  congrArg (fun y => y.2.2) (s.eqn x hx)

lemma Fixed.y_zero (s : Fixed w h k a) : (a 0).1 = init h k := by
  rw [s.y (show (0:ℝ) ∈ Span from ⟨le_rfl,zero_le_one⟩),integrate_zero,sub_zero]

lemma Fixed.y_deriv (s : Fixed w h k a) (hx : x ∈ Interior) :
    HasDerivAt (fun t => (a t).1) (-(gWeight x • G w h k a x)) x := by
  apply ((integrate_deriv (G_cont s.zone h k s.cont) hx).const_sub _).congr_of_eventuallyEq
  exact (isOpen_Ioo.eventually_mem hx).mono fun _ ht => s.y (Ioo_subset_Icc_self ht)

lemma R_invert (hn : 2 ≤ |n|) {b c d : ℂ}
    (he : b = d*(evenWeight n*(c-x*b))) :
    (d*x-symbol n)*b = d*c := by
  have hd : (n:ℂ)^2-1 ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num) (even_symbol hn))
  rw [evenWeight,ite_eq_left hn] at he
  have ht := congrArg (fun z => ((n:ℂ)^2-1)*z) he
  field_simp at ht
  unfold symbol
  linear_combination ht

lemma Fixed.plus_off (s : Fixed w h k a) (hx : x ∈ Span) (hn : Even n) (hne : n ≠ 0) :
    ((x:ℂ)-symbol n)*(a x).2.1 n = drive false w h k a .plus x n := by
  have ht := congrArg (fun z : Modes => z n) (s.u hx)
  simp only [R_apply,Arc.sub_apply,Arc.smul_apply] at ht
  simpa only [one_mul] using R_invert (x := x) (b := (a x).2.1 n)
    (c := drive false w h k a .plus x n) (d := 1) (even_off hn hne) (by rwa [one_mul])

lemma Fixed.minus (s : Fixed w h k a) (hx : x ∈ Span) (hn : Even n) :
    (w*x-symbol n)*(a x).2.2 n = w*drive false w h k a .minus x n := by
  have ht := congrArg (fun z : Modes => z n) (s.v hx)
  rcases eq_or_ne n 0 with rfl|hne
  · simp only [Arc.add_apply,Arc.smul_apply,center_apply,ite_true,R_zero,mul_zero,add_zero] at ht
    rw [ht,centerFac,show symbol 0 = 1 by norm_num [symbol]]
    have hd := center_ne s.zone hx
    field_simp
  simp only [Arc.add_apply,Arc.smul_apply,center_apply,ite_eq_right hne,mul_zero,zero_add,
    R_apply,Arc.sub_apply] at ht
  exact R_invert (even_off hn hne) ht

end EvenFlow
end DelayedHopf
