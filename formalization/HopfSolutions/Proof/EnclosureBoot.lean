module

public import HopfSolutions.Proof.EnclosureTail

/-! Provisional bounds apply only on the strict past of a possible first crossing. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


structure Boot (w : ℂ) (a : Fields) (r : ℝ) : Prop where
  y : ‖(a r).1‖ ≤ 7/4
  x : ‖X a r‖ ≤ 1/2
  z : ‖Z a r‖ ≤ 1/2
  t : ‖T a r‖ ≤ 1/2
  u : UH a r ≤ 1/16
  v : VH a r ≤ 1/16
  g : ‖G w 1 0 a r‖ ≤ 1/2

def Past (w : ℂ) (a : Fields) (r : ℝ) := ∀ t ∈ Ico (0:ℝ) r, Boot w a t

variable {w : ℂ} {a : Fields} {r v : ℝ}

lemma Past.mono (P : Past w a r) (h : v ≤ r) : Past w a v :=
  fun t ht => P t ⟨ht.1,ht.2.trans_le h⟩

lemma component_x (a : Fields) (v : ℝ) : second (component a .plus v) = X a v := by
  simp [X,component,second_apply,atom_apply]

lemma component_tail (a : Fields) (v : ℝ) : ‖tail (component a .plus v)‖ = UH a v := by
  simp [UH,component,real_scale,tail_atom]

lemma Boot.plus (b : Boot w a v) (s : Model w a) (hv : v ∈ Span) :
    PairBound (component a .plus v) (7/4*fWeight v) (9/16) := by
  constructor
  · rw [component_center s.shapes hv,norm_smul,Real.norm_of_nonneg (fWeight_nn hv.2),mul_comm]
    exact mul_le_mul_of_nonneg_right b.y (fWeight_nn hv.2)
  apply (off_le ((s.trace .plus).shape v hv)).trans
  rw [component_x,component_tail]
  linarith only [b.x,b.u]

lemma Boot.minus (b : Boot w a v) (s : Model w a) (hv : v ∈ Span) :
    PairBound (component a .minus v) (1/2) (9/16) := by
  refine ⟨b.z,(off_le (s.shapes v hv).2.2).trans ?_⟩
  change ‖T a v‖+VH a v ≤ _
  linarith only [b.t,b.v]

lemma log_ratio (hr : r ∈ Span) (hv : v ∈ Ioo (0:ℝ) r) :
    v ≤ v/r ∧ v/r < 1 := by
  have hp := hv.1.trans hv.2
  exact ⟨(le_div_iff₀ hp).mpr (mul_le_of_le_one_right hv.1.le hr.2),
    (div_lt_one hp).mpr hv.2⟩

lemma log_plus (s : Model w a) (hr : r ∈ Span) (hv : v ∈ Ioo (0:ℝ) r) (b : Boot w a v) :
    cost 0.687 0.378 (component a .plus v) ≤
      0.687*(7/4)*fWeight (v/r) + 0.378*(9/16) := by
  have ht := b.plus s ⟨hv.1.le,hv.2.le.trans hr.2⟩
  have hf := fWeight_le (log_ratio hr hv).1 (log_ratio hr hv).2
  unfold cost
  linarith only [ht.zero,ht.rest,hf]

lemma log_minus (s : Model w a) (hr : r ∈ Span) (hv : v ∈ Ioo (0:ℝ) r) (b : Boot w a v) :
    cost 0.687 0.378 (component a .minus v) ≤
      0*fWeight (v/r) + (0.687/2 + 0.378*(9/16)) := by
  have ht := b.minus s ⟨hv.1.le,hv.2.le.trans hr.2⟩
  unfold cost
  linarith only [ht.zero,ht.rest]

end Enclosure
end DelayedHopf
