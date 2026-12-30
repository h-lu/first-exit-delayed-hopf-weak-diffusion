module

public import HopfSolutions.Proof.TrackLinear

/-! The exact first variation and a second-order remainder for the two cubic rows. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Tracks

open Passage Cells

variable {i : Channel} {n : ℤ} {d m : ℕ} {u w : Jet} {U V : ℂ → Jet} {S : Set ℂ}

variable {h : Jet} {A M D : ℝ}

def tangent (w h : Jet) := triple h w w + triple w h w + triple w w h

lemma cubic_sub (hu : Lines u) (hw : Lines w) : cubic u - cubic w =
    triple (u-w) u u + triple w (u-w) u + triple w w (u-w) := by
  rw [triple_sub1 hw hu hu hu,triple_sub2 hw hw hu hu,triple_sub3 hw hw hw hu,cubic_eq,cubic_eq]
  abel

lemma tangent_sub (hu : Lines u) (hw : Lines w) (hh : Lines h) :
    tangent w (u-h) = tangent w u - tangent w h := by
  rw [tangent,triple_sub1 hh hw hw hu,triple_sub2 hw hh hw hu,triple_sub3 hw hw hh hu]
  unfold tangent; abel

lemma tangent_smul (hw : Lines w) (hh : Lines h) (t : ℂ) :
    tangent w (t • h) = t • tangent w h := by
  rw [tangent,triple_smul1 hh hw hw,triple_smul2 hw hh hw,triple_smul3 hw hw hh]
  simp [tangent,smul_add]

lemma second_order (hu : Lines u) (hw : Lines w) (hh : Lines h) :
    cubic u - cubic w - tangent w h =
      tangent w (u-w-h) + triple (u-w) (u-w) u + triple (u-w) w (u-w) +
      triple w (u-w) (u-w) := by
  have hb := hu.sub hw
  rw [cubic_sub hu hw,tangent_sub hb hw hh,
    triple_sub2 hb hw hu hu,triple_sub3 hb hw hw hu,triple_sub3 hw hb hw hu]
  unfold tangent
  abel

lemma bound_three {a b c : ℂ} {x y z : ℝ} (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) (hc : ‖c‖ ≤ z) :
    ‖a+b+c‖ ≤ x+y+z :=
  (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add ha hb)) hc)

lemma tangent_bound (hw : Bound w A) (hh : Bound h M) (hd : d ≤ m) (i n) :
    ‖tangent w h i n d‖ ≤ 3*fee m*A^2*M*sqTail n := by
  simp only [tangent,Pi.add_apply]
  exact (bound_three (triple_bound hh hw hw hd i n) (triple_bound hw hh hw hd i n)
    (triple_bound hw hw hh hd i n)).trans_eq (by ring)

lemma cubic_lip (hu : Bound u A) (hw : Bound w A) (hh : Bound (u-w) M)
    (hd : d ≤ m) (i n) :
    ‖cubic u i n d - cubic w i n d‖ ≤ 3*fee m*A^2*M*sqTail n := by
  change ‖(cubic u - cubic w) i n d‖ ≤ _
  rw [cubic_sub hu.lines hw.lines]
  simp only [Pi.add_apply]
  exact (bound_three (triple_bound hh hu hu hd i n) (triple_bound hw hh hu hd i n)
    (triple_bound hw hw hh hd i n)).trans_eq (by ring)

lemma cubic_quadratic (hu : Bound u A) (hw : Bound w A) (hh : Lines h)
    (hM : Bound (u-w) M) (he : Bound (u-w-h) D) (hd : d ≤ m) (i n) :
    ‖cubic u i n d - cubic w i n d - tangent w h i n d‖ ≤
      (3*fee m*A^2*D + 3*fee m*A*M^2)*sqTail n := by
  change ‖(cubic u - cubic w - tangent w h) i n d‖ ≤ _
  rw [second_order hu.lines hw.lines hh]
  simp only [Pi.add_apply,add_assoc (tangent w (u-w-h) i n d)]
  exact ((norm_add_le ..).trans (add_le_add (tangent_bound hw he hd i n)
    (bound_three (triple_bound hM hM hu hd i n) (triple_bound hM hw hM hd i n)
      (triple_bound hw hM hM hd i n)))).trans_eq (by ring)

lemma Good.lines (hu : Good S U) {z : ℂ} (hz : z ∈ S) : Lines (U z) := by
  obtain ⟨_,_,hm⟩ := hu.bounded
  exact (hm z hz).lines

lemma cont_tangent (hu : Good S U) (hv : Good S V) (i n d) :
    ContinuousOn (fun z => tangent (U z) (V z) i n d) S :=
  ((cont_triple hv hu hu i n d).add (cont_triple hu hv hu i n d)).add (cont_triple hu hu hv i n d)

end Tracks
end DelayedHopf
