module

public import HopfSolutions.Proof.ReturnEdge

/-! The sampled point is on the edge, before the chart crossing and after closest approach. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ReturnMap

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part
open ZeroMode ZeroMode.Estimates ZeroMode.Scalar

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}

structure Anchor (h : Scene a b η χ χ₀ ρ κ C K L H F) (x : ℝ) (t : ℂ) : Prop where
  vertex : (F.right:ℂ) ∈ h.region
  center : F.center = some x
  on_edge : t.im = a.p*(F.right-t.re)
  after : x-ρ ≤ t.re
  high : a.Y-ρ ≤ t.im
  out : 0 ≤ (a.Λ*shiftedGap a η χ h.X t).im

namespace Anchor
variable (d : Anchor h x t)
include d

lemma before : t.re ≤ crossing a F ρ := by
  rw [crossing,le_sub_comm,div_le_iff₀ h.valid.p_pos,mul_comm,← d.on_edge]
  exact d.high

lemma first : F.left ≤ t.re :=
  (lower_left h.shape h.size d.center).trans d.after

lemma on_line : edge a F t.re = t :=
  Complex.ext (edge_re h.valid ..) ((edge_im ..).trans d.on_edge.symm)

lemma path : Estimates.Path h .direct F.right (Icc (crossing a F ρ) F.right) :=
  build h d.vertex _ (d.first.trans d.before)

lemma flight : Flight h x (edge a F (crossing a F ρ)) :=
  ⟨d.center,d.path.stays (left_mem_Icc.mpr (at_crossing h)),
    (d.after.trans d.before).trans_eq (edge_re h.valid ..).symm,(crossed h.valid ..).ge⟩

lemma mindist (hs : s ∈ Icc t.re (edge a F (crossing a F ρ)).re) :
    F.dist a t ≤ F.dist a (along (edge a F (crossing a F ρ)) (ray a) s) := by
  have he := d.flight.equal (show t.re ∈ Icc (x-ρ) (edge a F (crossing a F ρ)).re from
    ⟨d.after,hs.1.trans hs.2⟩)
  rw [edge_along h.valid,d.on_line] at he
  rw [← he,← d.flight.equal (show s ∈ Icc (x-ρ) (edge a F (crossing a F ρ)).re from
    ⟨d.after.trans hs.1,hs.2⟩),edge_along h.valid]
  have hh := advancing d.out hs.1
  conv_rhs at hh => rw [← d.on_line,edge_along h.valid]
  exact hh

lemma inner (q : ZeroMode.Prepared h) :
    Link (patchCost a b χ₀ ρ C K L H) (η*scale3 (F.dist a t))
      (moment0 h t) (moment0 h (edge a F (crossing a F ρ))) := by
  have hs := d.before.trans_eq (edge_re h.valid F (crossing a F ρ)).symm
  have ht := d.flight.route.triangle_at (show t.re ∈ Icc (x-ρ)
    (edge a F (crossing a F ρ)).re from ⟨d.after,hs⟩)
  rw [edge_along h.valid,d.on_line] at ht
  have hv := patch_link q d.flight d.after hs (h.range ht).rp (fun _ => d.mindist)
  rw [edge_along h.valid,d.on_line] at hv
  exact hv

end Anchor

end ReturnMap
end DelayedHopf
