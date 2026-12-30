module

public import HopfSolutions.Proof.ZeroLine

/-! Application of the weighted estimate to the actual direct component. -/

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

def lineCost (a : Data) (b : Setup) (χ₀ ρ C K L H : ℝ) :=
  Scalar.cost χ₀ (tipRate a b H) (tipFee a b ρ C K L H)
    (leftCost a b ρ C K L H + changeCost a ρ L)

lemma line_nn (ha : a.Valid) (b : Setup) (χ₀ ρ C H : ℝ) (hk : 0 ≤ K) (hl : 0 < L) :
    0 ≤ lineCost a b χ₀ ρ C K L H :=
  Scalar.cost_nn _ _ (tipFee_pos ha hl b ρ C K H).le
    (add_nonneg (through_pos a b ρ C K L H hk).le (change_nn a ρ L))

open Estimates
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

theorem incoming (q : Prepared h) (hi : (a.Λ*shiftedGap a η χ h.X z/η).im ≤ 0) :
    size h .upper .direct z ≤ lineCost a b χ₀ ρ C K L H*η/F.dist a z := by
  have hy (s) (hs : s ∈ Icc (x-ρ) z.re) :
      ‖shiftedGap a η χ h.X (along z (ray a) z.re)‖ ≤
        ‖shiftedGap a η χ h.X (along z (ray a) s)‖ := by
    rw [along_top]
    exact incoming_dist h.ep hi hs.2
  have ht := (flight.inequality q).incoming flight.after
    (add_nonneg (through_pos a b ρ C K L H h.level.Kpos.le).le (change_nn a ρ L))
    (flight.start q) hy
  rw [flight.equal (right_mem_Icc.mpr flight.after),along_top] at ht
  exact ht
end Flight

end ZeroMode
end DelayedHopf
