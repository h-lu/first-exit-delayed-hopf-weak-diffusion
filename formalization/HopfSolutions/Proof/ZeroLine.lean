module

public import HopfSolutions.Proof.ZeroRay

/-! The corrected scalar inequality on the closed segment entering the upper chart. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ZeroMode

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

open Estimates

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
    Field.Interior a η χ h.W h.v h.X .upper t (κ*F.dist a t) (F.dist a t) C :=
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

end ZeroMode
end DelayedHopf
