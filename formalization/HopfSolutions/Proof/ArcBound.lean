module

public import HopfSolutions.Proof.ArcMesh03
public import HopfSolutions.Proof.ArcMesh13
public import HopfSolutions.Proof.ArcMesh23
public import HopfSolutions.Proof.ArcMesh33
public import HopfSolutions.Proof.ArcMesh43

/-! The closed parameter intervals cover both endpoints and all intermediate diffusion ratios. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


open Cert

theorem arc_bound (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) :
    (Limit 1 0 (arc p)).re < -(2/25) := by
  have ht := (((Band0.covers.join Band1.covers).join Band2.covers).join
    (Band3.covers.join Band4.covers))
  norm_num only [zero_div,div_self (by norm_num : (5:ℝ) ≠ 0)] at ht
  exact ht p hp hp

end Enclosure
end DelayedHopf
