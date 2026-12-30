module

public import HopfSolutions.Proof.SegmentPiece

/-! From the fixed comparison on a segment to the inner and outer scalar inequalities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Segment

open Passage Tracks Spectral Carrier Scaled Modal
open DelayedHopf.Growth hiding amp

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}

lemma distance_D (hp : p ≠ .outer) (a : Data) (η χ : ℝ) (X : Space) (z : ℂ) (s : ℝ) :
    HasDerivAt (fun y => Field.distance a η χ X (along z 1 y) p) (-1) s := by
  cases p
  · contradiction
  · exact (along_deriv z 1 s).const_sub _
  have he := (along_deriv z 1 s).const_sub
    ((shifted a η χ (tx a η X):ℂ) - Complex.I*a.Y)
  simpa [Field.distance,shiftedGap,sub_eq_add_neg,add_assoc] using he

lemma central_D (hp : p ≠ .outer)
    (hz : Field.distance a η χ X (along z 1 s) p ∈ Complex.slitPlane) :
    CentralD χ (fun x => Field.reference a η χ X (along z 1 x) p) s
      (Field.distance a η χ X (along z 1 s) p) := by
  intro i j
  have hh := Field.reference_D hz hp i j
  have ht := hh.scomp s (along_deriv z 1 s)
  rw [one_smul] at ht
  exact ht

variable (h : Scene a b η χ χ₀ ρ κ C K L H F)

include h
lemma Scene.clear (ht : t ∈ triangle a F.left F.right) (hp : Atlas.Region a F ρ t p)
    (hi : p ≠ .outer) :
    let z := Field.distance a η χ h.X t p
    0 ≤ (a.Λ*z).re ∨ 0 ≤ (a.Λ*conj z).re := by
  cases p
  · contradiction
  · left
    obtain ⟨x,hx,_⟩ := hp
    have hv := h.shape.clearance ht
    have he := h.shape.center x hx
    rw [h.attached] at hx
    rw [← he,(Atlas.center_iff.mp hx).2] at hv
    exact h.shape.budget.1.le.trans hv
  right
  obtain ⟨x,hx,_⟩ := hp
  have hv := h.shape.clearance (mirror ht)
  have he := h.shape.center x hx
  rw [h.attached] at hx
  rw [← he,(Atlas.center_iff.mp hx).2] at hv
  rw [Field.distance,starRingEnd_self_apply]
  exact h.shape.budget.1.le.trans hv

omit h
lemma amp_anti (hρ : 0 < ρ) (hr : ρ ≤ r) : amp r ≤ amp ρ := by
  simpa only [one_div,amp] using one_div_le_one_div_of_le
    (Real.sqrt_pos.mpr hρ) (Real.sqrt_le_sqrt hr)

namespace Piece
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (g : Piece h z p x y)
include g

lemma interior (hi : p ≠ .outer) (hs : s ∈ Icc x y) :
    let t := along z 1 s
    Field.Interior a η χ h.W h.v h.X p t (κ*F.dist a t) (F.dist a t) C :=
  h.cover.inner _ (g.route.triangle_at hs) p hi (g.chart s hs)

lemma inner (hi : p ≠ .outer) (hb : SmallOn h z p x y) (hs : s ∈ Icc x y) :
    Radial.InnerAt a b η χ H F (h.distance z p) (h.ref z p) (h.Y z p) (Icc x y) s := by
  have hh := g.interior hi hs
  have ht := g.route.triangle_at hs
  have he : ‖h.distance z p s‖ = F.dist a (along z 1 s) := hh.norm
  have hr := h.range ht
  have hw := h.wmem ht
  rw [(one_slope h.valid).re] at hw
  refine ⟨distance_D hi ..,h.clear ht (g.chart s hs) hi,?_,g.route.right hs,
    central_D hi hh.slit,_,_,?_,g.evolve hs,?_⟩
  · rw [he]
    have hu := h.shape.radius_bound h.hr.Rpos h.hr.spare ht
    rw [(one_slope h.valid).re] at hu
    exact Radial.weight_le h.hr hr hu
  · rw [he]
    exact central_data hh hr h.level.disk hw h.level.Hge (h.beta_bound.trans h.level.extend)
      h.level.coeff.le (h.level.main.trans h.level.extend) h.level.variation _
  rw [he]
  exact (g.load hs hb).mono (mul_le_mul_of_nonneg_right h.level.source hr.price_pos.le)
end Piece


def cost (a : Data) (b : Setup) (H M : ℝ) :=
  max (Radial.regularCost a H M) (Radial.finalCost a b H M)

lemma cost_pos (a : Data) (b : Setup) (H : ℝ) (hm : 0 ≤ M) : 0 < cost a b H M :=
  lt_max_of_lt_left (by unfold Radial.regularCost; positivity)

namespace Piece
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
lemma outer (g : Piece h z .outer x y) (hb : SmallOn h z .outer x y) (hs : s ∈ Icc x y) :
    Radial.OuterAt a b η χ H F (h.Y z .outer) (Icc x y) s := by
  have ht := g.route.triangle_at hs
  have hr := h.range ht
  have hu : ρ ≤ F.dist a (along z 1 s) := g.chart s hs
  have ha := amp_anti h.level.pos hu
  refine ⟨g.route.right hs,_,_,?_,g.evolve hs,?_⟩
  · exact (g.at_s hs).base.mono
      ((mul_le_mul_of_nonneg_left ha h.level.Lpos.le).trans h.level.regular)
  apply (g.load hs hb).mono
  have hh := mul_le_mul_of_nonneg_right h.level.away h.ep.le
  apply le_trans _ hh
  rw [price]
  have he := h.ep
  have hv := h.level.forcing h.valid
  exact (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.ap.le ha 5) he.le)
    hr.w1 hr.w0.le (mul_pos he (pow_pos (hr.ap.trans_le ha) 5)).le) hv).trans_eq (by ring)

lemma sharp (g : Piece h z p x y) (hxy : x ≤ y) (hb : SmallOn h z p x y)
    (hm : 0 ≤ M) (hx : Each (bigDegree b η) (F.rad b η x) (h.Y z p x) (M*η)) :
    Each (bigDegree b η) (F.rad b η y) (h.Y z p y)
      (cost a b H M * improved η (F.dist a (along z 1 y))) := by
  have hy : y ∈ Icc x y := ⟨hxy,le_rfl⟩
  have hr := h.range (g.route.triangle_at hy)
  have hc := h.beta_bound.trans h.level.extend
  by_cases hi : p = .outer
  · subst p
    have hw := (sub_le_sub (g.route.right hy) g.left).trans h.slice.width
    apply (Radial.regular h.hr h.level.Hpos h.level.lambda hc hxy hw
      (fun s hs => g.outer hb hs) hm hx).mono
    exact mul_le_mul (le_max_left ..) hr.lower hr.ep.le (cost_pos a b H hm).le
  have hv := Radial.inner h.hr h.level.Hge h.level.lambda h.room hxy
    (fun s hs => g.inner hi hb hs) hm hx
  rw [show ‖h.distance z p y‖ = F.dist a (along z 1 y) from (g.interior hi hy).norm] at hv
  exact hv.mono (mul_le_mul_of_nonneg_right (le_max_right ..) (hr.ep.le.trans hr.lower))

end Piece
end Segment
end DelayedHopf
