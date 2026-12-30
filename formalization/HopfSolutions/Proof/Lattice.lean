module

public import HopfSolutions.Proof.Thin

/-! Lemma 2.1. A finite interval cover independent of the small parameter and both moving levels. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Geometry


open Clock

variable {a : Data} {n : ℕ}

lemma global_band (ha : a.Valid) (n : ℕ) :
    ∃ K : ℝ, ∀ η : ℝ, (∀ y : ℝ, (y:Space) ∈ sublevel a η (3*tiny n) → Chart a η y n) →
      Thin a η (tiny n) (n+1) K := by
  obtain ⟨t,_,hfin,hcov⟩ :=
    (isCompact_Icc (a := (0:ℝ)) (b := 2*π)).finite_cover_balls (half_pos (tiny_pos n))
  let F := hfin.toFinset
  refine ⟨F.card * constant (tiny n) (n+1),fun η hη h hh v hv => ?_⟩
  rw [projected_length (strip_meas ha _ _ _) 0,zero_add]
  let E := {y : ℝ | (y:Space) ∈ Clock.strip a η h v ∧ y ∈ Ioc 0 (2*π)}
  let A (z : ℝ) := E ∩ Metric.ball z (tiny n/2)
  have he : E = ⋃ z ∈ F, A z := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,hy'⟩ := mem_iUnion₂.mp (hcov (Ioc_subset_Icc_self hy.2))
      exact mem_iUnion₂.mpr ⟨z,hfin.mem_toFinset.mpr hz,hy,hy'⟩
    · intro hy
      obtain ⟨z,_,hz⟩ := mem_iUnion₂.mp hy
      exact hz.1
  change volume.real E ≤ _
  rw [he]
  refine (measureReal_biUnion_finset_le F A).trans ?_
  rw [mul_assoc,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun z _ => local_band hη hh hv (fun y hy => hy.1.1) ?_
  intro x hx y hy
  rw [← Real.dist_eq]
  exact (dist_triangle_right x y z).trans_lt (by
    linarith [Metric.mem_ball.mp hx.2,Metric.mem_ball.mp hy.2])

theorem lattice (ha : a.Valid) : ∃ g, Lattice a g := by
  obtain ⟨n,hu⟩ := charts ha
  obtain ⟨K,hK⟩ := global_band ha n
  have ht := tiny_pos n
  refine ⟨tiny n,ht,clockExists ha,n+1,tiny n,tiny n,max (size n) K,Nat.succ_pos _,ht,ht,
    (size_pos _).trans_le (le_max_left _ _),?_⟩
  filter_upwards [hu] with η hη
  constructor
  · intro x hx
    have hc := hη x hx
    obtain ⟨j,hj,hr⟩ := hc.real
    obtain ⟨h1,_,_,G,hA,hB,hg⟩ := hc
    exact ⟨h1,⟨j,hj,(hr x (by simpa)).2⟩,G,hA,fun z hz =>
      (hB z hz).1.trans (le_max_left _ _),hg⟩
  intro h hh v hv
  exact (hK η hη h hh v hv).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hv.1.le _))

end Geometry
end DelayedHopf
