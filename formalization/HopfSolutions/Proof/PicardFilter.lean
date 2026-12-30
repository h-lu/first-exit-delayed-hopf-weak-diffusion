module

public import HopfSolutions.Proof.PicardHeat

/-! Collecting admissible centers into one filter for uniform estimates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Picard

open Metric Persist
variable {a : Data} {η χ s t r R x y v δ A B C D H K M P : ℝ}
variable {X : Space} {f g : ℂ → ℂ} {u : Trajectory} {z w : ℂ} {n m : ℕ}

variable {d : Frame} {l : Filter Frame} {F G U W V : Family}

structure Admissible (a : Data) (A K : ℝ) (d : Frame) : Prop where
  phase : |d.χ| ≤ Spin.angle a
  drift : ∀ t ∈ (life d.η), |era d.η d.s t-(plateau a d.η)| ≤ K*d.η^2
  seed : ∃ u, Sheet a d.η u d.X d.s A d.f

def net (a : Data) (A K : ℝ) :=
  Filter.comap Frame.η (𝓝[>] (0:ℝ)) ⊓ Filter.principal {d | Admissible a A K d}

lemma net_iff {Q : Frame → Prop} :
    (∀ᶠ d in net a A K, Q d) ↔
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ d : Frame, d.η = η → Admissible a A K d → Q d := by
  rw [net,eventually_inf_principal,eventually_comap]
  rfl

structure Regime (a : Data) (l : Filter Frame) : Prop where
  valid : a.Valid
  vanishes : Vanishes l
  data : ∃ A K, 0 < A ∧ 0 < K ∧ ∀ᶠ d in l, Admissible a A K d

lemma regime (ha : a.Valid) (hA : 0 < A) (hK : 0 < K) : Regime a (net a A K) := by
  refine ⟨ha,?_,A,K,hA,hK,net_iff.mpr (Eventually.of_forall fun _ _ _ h => h)⟩
  exact tendsto_comap.mono_left inf_le_left

lemma Regime.phase (q : Regime a l) : ∀ᶠ d in l, |d.χ| ≤ 1 := by
  obtain ⟨_,_,_,_,h⟩ := q.data
  exact h.mono fun _ hf => Spin.angle_one hf.phase

lemma Regime.plateau (q : Regime a l) :
    ∀ᶠ d in l, a.p ≤ (plateau a d.η) ∧ (plateau a d.η) ∈ Ioc 0 2 := by
  filter_upwards [q.vanishes.eventually ((Logistic.plateau_tendsto a).eventually_le_const
    (q.valid.p_lt_one.trans one_lt_two))] with d hd
  exact ⟨(q.valid.plateau_gt d.small.1).le,q.valid.plateau_pos d.small.1,hd⟩

end Picard
end DelayedHopf
