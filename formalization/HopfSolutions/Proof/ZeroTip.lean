module

public import HopfSolutions.Proof.ZeroPrincipal

/-! Closed scalar inequality on the upper characteristic, with uniform phase dependence. -/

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

def tipRate (a : Data) (b : Setup) (H : ℝ) := 2*variationCost H*Radial.factor a b
def tipFee (a : Data) (b : Setup) (ρ C K L H : ℝ) :=
  4*L^3*oppositeCost a L + |forcingCost a b ρ C K L H|

lemma tipRate_pos (hh : Room a b η) (hp : 0 < H) : 0 < tipRate a b H := by
  have := Radial.factor_pos hh
  unfold tipRate variationCost; positivity

lemma tipFee_pos (ha : a.Valid) (hl : 0 < L) (b : Setup) (ρ C K H : ℝ) :
    0 < tipFee a b ρ C K L H := by
  have := opposite_pos ha hl
  unfold tipFee; positivity

namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (q : Prepared h)
include q


omit q in
lemma upper_rest (ht : t ∈ h.region) (hu : upper a F ρ t) :
    2*Estimates.measure h t (rest h .upper .direct t (principal χ (shiftedGap a η χ h.X t))) ≤
      tipRate a b H*(Radial.sumWeight η (F.dist a t)/F.dist a t)*size h .upper .direct t := by
  have hp := in_upper h.shape h.size ht.1 hu
  have hr := h.range ht.1
  have hd := central_data (h.cover.inner _ ht.1 .upper (by intro he; cases he) hp) hr h.level.disk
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
    Estimates.measure h t (loading h .upper .direct t (principal χ (shiftedGap a η χ h.X t))) ≤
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

end ZeroMode
end DelayedHopf
