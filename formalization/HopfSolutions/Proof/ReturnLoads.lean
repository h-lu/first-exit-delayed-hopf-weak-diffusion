module

public import HopfSolutions.Proof.ReturnSpatial

/-! Uniform bounds on the spatial and algebraic pieces of the transported mode. -/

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

def spatialK (a : Data) (b : Setup) (χ₀ ρ C K L H : ℝ) :=
  6*unitCost a*(zeroCost a b χ₀ ρ C K L H + correctionCost a L)

lemma spatialK_pos (h : Scene a b η χ χ₀ ρ κ C K L H F) :
    0 < spatialK a b χ₀ ρ C K L H := by
  have := Prepared.zero_pos h
  have := unit_pos h.valid
  have := correction_nn a L
  unfold spatialK
  positivity

lemma gap_bound (q : ZeroMode.Prepared h) (ht : t ∈ h.region) (i : Channel) :
    Estimates.error h i t ≤ zeroCost a b χ₀ ρ C K L H := by
  have hr := h.range ht.1
  exact (q.global ht i).trans (mul_le_of_le_one_right (Prepared.zero_pos h).le
    (Real.rpow_le_one (div_pos h.ep hr.rp).le ((div_le_one hr.rp).mpr hr.small) (by norm_num)))

lemma spatial_cost (q : ZeroMode.Prepared h) (ht : t ∈ h.region) (hp : Atlas.Region a F ρ t p)
    (hc : ‖c‖ ≤ 3) (i : Channel) :
    ‖second a η i c (project (bigDegree b η) (Z h p i t)) 0‖ ≤
      spatialK a b χ₀ ρ C K L H * η := by
  have hr := h.range ht.1
  have ha : correctionCost a L*η*amp (F.dist a t)^2 ≤ correctionCost a L := by
    rw [mul_assoc,hr.ratio]
    exact mul_le_of_le_one_right (correction_nn a L) (pow_le_one₀ hr.fp.le hr.f1)
  exact second_center h.valid h.ep (radius ht)
    ((q.corrected_size ht hp i).trans (add_le_add (gap_bound q ht i) ha)) hc i

lemma value_change (q : ZeroMode.Prepared h) (ht : t ∈ h.region) (hp : Atlas.Region a F ρ t p)
    (i : Channel) :
    |‖Z h p i t 0‖ - ‖Estimates.gap h i t 0‖| ≤ correctionCost a L*η / F.dist a t := by
  have hw := (h.wpos ht.1).le
  have he := at_zero hw (q.algebraic_small ht hp i)
  refine (abs_norm_sub_norm_le ..).trans ?_
  change ‖(Estimates.gap h i t 0 - ZeroMode.correction a η χ h.X t (h.P p t) i 0) -
    Estimates.gap h i t 0‖ ≤ _
  rw [sub_right_comm,sub_self,zero_sub,norm_neg]
  rwa [amp_sq (h.range ht.1).rp,← div_eq_mul_inv] at he

lemma centered_load (q : ZeroMode.Prepared h) (ht : t ∈ h.region) (hp : Atlas.Region a F ρ t p)
    (i : Channel) (v : ℂ) :
    ‖loading h p i t v 0‖ ≤
      2*(‖rest h p i t v 0‖ + 2*L^3*amp (F.dist a t)^2*‖Estimates.gap h i.other t 0‖) +
      |forcingCost a b ρ C K L H| *η*amp (F.dist a t)^4 := by
  have hh := h.stage ht hp
  have hw := hh.radius.le
  have hb : ‖couple h p i t 0‖ ≤ 2*L^3*amp (F.dist a t)^2*‖Estimates.gap h i.other t 0‖ := by
    rw [couple,flat_off]
    exact at_zero hw (off_le hh.base hw h.beta_bound (flat_norm _ _ _).le i)
  simp only [loading,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply (norm_add_le ..).trans
  rw [norm_mul]
  have he := h.ep
  exact add_le_add (mul_le_mul ((velocity_slope h.valid i 0).bound h.valid)
    ((norm_add_le ..).trans (add_le_add le_rfl hb)) (norm_nonneg _) (by norm_num))
    ((at_zero hw (q.forcing_bound ht hp i)).trans (by gcongr; exact le_abs_self _))

end ReturnMap
end DelayedHopf
