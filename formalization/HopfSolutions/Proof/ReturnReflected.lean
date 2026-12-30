module

public import HopfSolutions.Proof.ReturnEnergy

/-! The reflected equation and an order-η bound for its energy on a regular edge. -/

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

def reflectedK (a : Data) (b : Setup) (χ₀ ρ C K L H : ℝ) :=
  6*unitCost a*zeroCost a b χ₀ ρ C K L H + tiltCost L/ρ

lemma ray_norm (ha : a.Valid) : ‖ray a‖ ≤ 3 :=
  ((velocity_slope ha .direct 0).bound ha).trans (by norm_num)

lemma ray_real (a : Data) (η : ℝ) :
    (fast a η .reflected (ray a)).re = 2*a.p/η := by
  simp [fast,ray,velocity,Channel.coeff,Data.Λ]
  ring

lemma trackR_D (q : ZeroMode.Prepared h) (g : Estimates.Path h .direct z I) (hs : s ∈ I)
    (hr : ρ ≤ F.dist a (along z (ray a) s)) :
    ∃ e, HasDerivWithinAt (trackR h z) (fast a η .reflected (ray a)*trackR h z s+e) I s ∧
      ‖e‖ ≤ reflectedK a b χ₀ ρ C K L H := by
  have ht := g.stays hs
  have hw := (h.wpos ht.1).le
  refine ⟨_,offset_D g hs .reflected (Nat.zero_le _),?_⟩
  apply (norm_add_le ..).trans
  have he := second_center h.valid h.ep (radius ht)
    (gap_bound q ht .reflected) (ray_norm h.valid) .reflected
  have hu := unit_pos h.valid
  have hv := Prepared.zero_pos h
  have hl := h.level.Lpos
  apply add_le_add (he.trans (mul_le_of_le_one_right (by positivity) (h.range ht.1).eta))
  exact (at_zero hw (q.load ht (ray_norm h.valid) .reflected)).trans
    (div_le_div_of_nonneg_left (hl.le.trans (tilt_ge hl)) h.level.pos hr)

lemma power_sq (hr : 0 < r) (hu : r ≤ 1) : power r ^ 2 ≤ r := by
  rw [power,← Real.rpow_mul_natCast hr.le]
  exact Real.rpow_le_self_of_le_one hr.le hu (by norm_num)

def energyK (a : Data) (b : Setup) (χ₀ ρ C K L H : ℝ) :=
  (zeroCost a b χ₀ ρ C K L H)^2 / ρ

lemma energy_size (q : ZeroMode.Prepared h) (ht : t ∈ h.region) (hr : ρ ≤ F.dist a t) :
    ‖Estimates.gap h .reflected t 0‖^2 ≤ energyK a b χ₀ ρ C K L H*η := by
  have hh := h.range ht.1
  have hl := at_zero (h.wpos ht.1).le (q.global ht .reflected)
  refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans ?_
  rw [mul_pow,energyK,div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((power_sq (div_pos h.ep hh.rp) ((div_le_one hh.rp).mpr hh.small)).trans
      (div_le_div_of_nonneg_left h.ep.le h.level.pos hr)) (sq_nonneg _)

end ReturnMap
end DelayedHopf
