module

public import HopfSolutions.Proof.SweepAway

/-! Fractional-power control of the directly amplified component at the upper pole. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Passage Tracks Carrier Scaled Modal
open DelayedHopf.Growth hiding amp part
open Segment
open Spectral hiding second

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c ξ : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}

variable {n : ℤ}

open ZeroMode
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

open DelayedHopf.Sweep.Estimates

namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (q : Prepared h)
include q


omit q in
lemma upper_rest (ht : t ∈ h.region) (hu : upper a F ρ t) :
    2*Estimates.measure h t (rest h .upper .direct t (ZeroMode.principal χ (shiftedGap a η χ h.X t))) ≤
      tipRate a b H*(Radial.sumWeight η (F.dist a t)/F.dist a t)*size h .upper .direct t := by
  have hp := in_upper h.shape h.size ht.1 hu
  have hr := h.range ht.1
  have hd := Moving.central_data (h.cover.inner _ ht.1 .upper (by intro he; cases he) hp) hr h.level.disk
    (h.wmem ht.1) h.level.Hge (h.beta_bound.trans h.level.extend)
    h.level.coeff.le (h.level.main.trans h.level.extend) h.level.variation (bigDegree b η)
  have hh := principal_error hd ((h.tune _ ht.1).size.trans h.level.extend) (Z h .upper .direct t)
  have hw := Radial.weight_le h.hr hr (h.shape.radius_bound h.hr.Rpos h.hr.spare ht.1)
  have hl := h.level.Hpos
  have hv := size_nn h ht .upper .direct
  apply (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hw hr.rp.le)
    (by unfold variationCost; positivity : 0 ≤ variationCost H)) hv)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  unfold tipRate; ring

lemma upper_load (ht : t ∈ h.region) (hu : upper a F ρ t) :
    Estimates.measure h t (loading h .upper .direct t (ZeroMode.principal χ (shiftedGap a η χ h.X t))) ≤
      tipRate a b H*(Radial.sumWeight η (F.dist a t)/F.dist a t)*size h .upper .direct t +
        tipFee a b ρ C K L H*η/(F.dist a t)^2 := by
  have hp := in_upper h.shape h.size ht.1 hu
  have hr := h.range ht.1
  have hl := h.level.Lpos
  have he := h.ep
  have ha : Estimates.error h Channel.direct.other t ≤ oppositeCost a L * η / F.dist a t :=
    q.opposite ht hu
  apply (q.load_size ht hp .direct _).trans
  rw [mul_add]
  apply (add_le_add (add_le_add (upper_rest ht hu)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by positivity)) (by norm_num)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) he.le)
      (by positivity))).trans_eq
  rw [show amp (F.dist a t)^4 = (amp (F.dist a t)^2)^2 by ring,amp_sq hr.rp,tipFee]
  ring
end Prepared

structure Flight (h : Scene a b η χ χ₀ ρ κ C K L H F) (x : ℝ) (z : ℂ) : Prop where
  center : F.center = some x
  here : z ∈ h.region
  after : x-ρ ≤ z.re
  high : a.Y-ρ ≤ z.im

namespace Flight
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (flight : Flight h x z)
include flight

lemma route : Path h .direct z (Icc (x-ρ) z.re) :=
  build h flight.here _ (lower_left h.shape h.size flight.center)

lemma top (hs : s ∈ Icc (x-ρ) z.re) : upper a F ρ (along z (ray a) s) :=
  backward_upper h.valid flight.center flight.high hs

lemma chart (hs : s ∈ Icc (x-ρ) z.re) :
    Atlas.Region a F ρ (along z (ray a) s) .upper :=
  in_upper h.shape h.size (flight.route.triangle_at hs) (flight.top hs)

lemma patch (hs : s ∈ Icc (x-ρ) z.re) :
    let t := along z (ray a) s
    Moving.Interior a η χ h.W h.v h.X h.ξ .upper t (κ*F.dist a t) (F.dist a t) C :=
  h.cover.inner _ (flight.route.triangle_at hs) .upper (by intro he; cases he) (flight.chart hs)

lemma equal (hs : s ∈ Icc (x-ρ) z.re) :
    ‖shiftedGap a η χ h.X (along z (ray a) s)‖ = F.dist a (along z (ray a) s) :=
  (flight.patch hs).norm

lemma angle_sign (hs : s ∈ Icc (x-ρ) z.re) :
    0 ≤ Scalar.turn (ray a) (shiftedGap a η χ h.X (along z (ray a) s)) := by
  apply Scalar.turn_nonneg
  have hx := flight.center
  have he := h.shape.center x hx
  have hv := h.shape.clearance (flight.route.triangle_at hs)
  rw [h.attached] at hx
  rw [← he,(Atlas.center_iff.mp hx).2] at hv
  exact h.shape.budget.1.le.trans hv

lemma start (q : Prepared h) :
    size h .upper .direct (along z (ray a) (x-ρ)) ≤
      (leftCost a b ρ C K L H + changeCost a ρ L)*η := by
  have ht := left_mem_Icc.mpr flight.after
  apply q.start_upper (flight.route.stays ht) _ (flight.top ht)
  intro y hy
  rw [(velocity_slope h.valid .direct 0).re,Option.some.inj (flight.center.symm.trans hy)]

end Flight

namespace Flight
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (flight : Flight h x z)
include flight


lemma inequality (q : Prepared h) :
    Scalar.Inequality η χ χ₀ (tipRate a b H) (tipFee a b ρ C K L H) (ray a)
      (fun y => shiftedGap a η χ h.X (along z (ray a) y))
      (fun y => size h .upper .direct (along z (ray a) y)) (Icc (x-ρ) z.re) := by
  refine ⟨velocity_norm h.valid _,(velocity_slope h.valid _ _).bound h.valid,
    (tipRate_pos h.hr h.level.Hpos).le,(tipFee_pos h.valid h.level.Lpos _ _ _ _ _).le,
    h.slice.phase,fun s _ => (along_deriv z (ray a) s).const_sub _,
    fun s hs => (flight.patch hs).slit,?_,fun s hs => flight.angle_sign hs,
    fun s hs => size_nn h (flight.route.stays hs) _ _,?_,?_⟩
  · intro s hs
    rw [flight.equal hs]
    exact h.range (flight.route.triangle_at hs)
  · have hd := Estimates.continuous (p := .upper) h
      (show along z (ray a) '' Icc (x-ρ) z.re ⊆ h.region from flight.route.stays.image_subset)
      (by rintro _ ⟨s,hs,rfl⟩; exact flight.chart hs) .direct
    exact hd.comp (by unfold along; fun_prop) (mapsTo_image _ _)
  intro s hs
  rw [flight.equal hs]
  exact (Estimates.support h flight.route hs (flight.chart hs) _).le
    (add_le_add le_rfl (q.upper_load (flight.route.stays hs) (flight.top hs)))

theorem direct (q : Prepared h) :
    size h .upper .direct z ≤ lineCost a b χ₀ ρ C K L H*Scalar.power (η/F.dist a z) := by
  have ht := (flight.inequality q).all_lines flight.after
    (add_nonneg (through_pos a b ρ C K L H h.level.Kpos.le).le (change_nn a ρ L))
    (flight.start q)
  rw [flight.equal (right_mem_Icc.mpr flight.after),along_top] at ht
  exact ht

end Flight

end Sweep
end DelayedHopf
