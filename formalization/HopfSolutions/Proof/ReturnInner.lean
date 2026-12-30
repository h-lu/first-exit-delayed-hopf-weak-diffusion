module

public import HopfSolutions.Proof.ReturnLoads

/-! Scalar diagonal error on the upper patch and its weighted inhomogeneous load. -/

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
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}

lemma inner_rest (ht : t ∈ h.region) (hu : upper a F ρ t) :
    2*‖rest h .upper .direct t (ZeroMode.principal χ (shiftedGap a η χ h.X t)) 0‖ ≤
      tipRate a b H*(Radial.sumWeight η (F.dist a t)/F.dist a t)*‖Z h .upper .direct t 0‖ := by
  have hp := in_upper h.shape h.size ht.1 hu
  have hr := h.range ht.1
  have hd := central_data (h.cover.inner _ ht.1 .upper (by intro he; cases he) hp) hr h.level.disk
    (h.wmem ht.1) h.level.Hge (h.beta_bound.trans h.level.extend)
    h.level.coeff.le (h.level.main.trans h.level.extend) h.level.variation (bigDegree b η)
  have hh := principal_error hd ((h.tune _ ht.1).size.trans h.level.extend) (Taylor.flat (Z h .upper .direct t 0))
  have hh' := at_zero (h.wpos ht.1).le hh
  rw [flat_norm,Pi.sub_apply,← flat_diagonal,Pi.smul_apply,smul_eq_mul,
    show Taylor.flat (Z h .upper .direct t 0) 0 = Z h .upper .direct t 0 by simp [Taylor.flat]] at hh'
  have hw := Radial.weight_le h.hr hr (h.shape.radius_bound h.hr.Rpos h.hr.spare ht.1)
  have hl := h.level.Hpos
  have hv := norm_nonneg (Z h .upper .direct t 0)
  apply (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ) ≤ 2)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hw hr.rp.le)
    (by unfold variationCost; positivity : 0 ≤ variationCost H)) hv)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  unfold tipRate; ring

def innerCost (a : Data) (b : Setup) (χ₀ ρ C K L H : ℝ) :=
  spatialK a b χ₀ ρ C K L H + tipFee a b ρ C K L H

lemma inner_pos (h : Scene a b η χ χ₀ ρ κ C K L H F) :
    0 < innerCost a b χ₀ ρ C K L H :=
  add_pos (spatialK_pos h) (tipFee_pos h.valid h.level.Lpos ..)

def load0 (h : Scene a b η χ χ₀ ρ κ C K L H F) (p : Patch) (t v : ℂ) :=
  second a η .direct (ray a) (project (bigDegree b η) (Z h p .direct t)) 0 +
    loading h p .direct t v 0

lemma inner_load (q : ZeroMode.Prepared h) (ht : t ∈ h.region) (hu : upper a F ρ t) :
    ‖load0 h .upper t (ZeroMode.principal χ (shiftedGap a η χ h.X t))‖ ≤
      tipRate a b H*(Radial.sumWeight η (F.dist a t)/F.dist a t)*‖Z h .upper .direct t 0‖ +
        innerCost a b χ₀ ρ C K L H*η/(F.dist a t)^2 := by
  have hp := in_upper h.shape h.size ht.1 hu
  have hr := h.range ht.1
  have hl := h.level.Lpos
  have he := h.ep
  have ha : ‖Estimates.gap h Channel.direct.other t 0‖ ≤ oppositeCost a L * η / F.dist a t :=
    at_zero (h.wpos ht.1).le (q.opposite ht hu)
  have hs := spatial_cost q ht hp
    (((velocity_slope h.valid .direct 0).bound h.valid).trans (by norm_num : (2:ℝ) ≤ 3)) .direct
  have hw := hs.trans (le_div_self (mul_nonneg (spatialK_pos h).le h.ep.le)
    (sq_pos_of_pos hr.rp) (pow_le_one₀ hr.rp.le hr.cap))
  apply (norm_add_le ..).trans
  apply (add_le_add hw (centered_load q ht hp .direct _)).trans
  rw [mul_add 2]
  apply (add_le_add le_rfl (add_le_add (add_le_add (inner_rest ht hu)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by positivity)) (by norm_num)))
      le_rfl)).trans_eq
  rw [show amp (F.dist a t)^4 = (amp (F.dist a t)^2)^2 by ring,amp_sq hr.rp,
    innerCost,tipFee]
  ring

end ReturnMap
end DelayedHopf
