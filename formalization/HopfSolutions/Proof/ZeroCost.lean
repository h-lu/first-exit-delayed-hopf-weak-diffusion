module

public import HopfSolutions.Proof.ZeroAlgebraic

/-! Forcing bound for the corrected zero mode, including the spatial projection. -/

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

lemma pnorm_sub (hw : 0 ≤ w) (m : ℕ) (f g : Field.Series) :
    pnorm m w (f-g) ≤ pnorm m w f + pnorm m w g := by
  simpa only [pnorm,Pi.add_apply,Pi.neg_apply,norm_neg,sub_eq_add_neg,Pi.sub_apply]
    using pnorm_add hw m f (-g)

def forcingCost (a : Data) (b : Setup) (ρ C K L H : ℝ) :=
  3*L*(L+correctionCost a L) + 2*(diagonalCost L*correctionCost a L +
    remainderCost L (oddFee a b ρ C K L H) + correctionCost a L)

namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (q : Prepared h)
include q

lemma algebraic (ht : t ∈ h.region) (hp : Atlas.Region a F ρ t p) (i : Channel) :
    pnorm (bigDegree b η) (κ*F.dist a t/2) (correction a η χ h.X t (h.P p t) i) ≤
      correctionCost a L*η*amp (F.dist a t)^2 := by
  have hs := h.stage ht hp
  exact correction_size hs.main hs.range hs.wp.le h.beta_bound hs.slope (q.forced_bound ht.1) i

lemma algebraic_small (ht : t ∈ h.region) (hp : Atlas.Region a F ρ t p) (i : Channel) :
    pnorm (bigDegree b η) (F.rad b η t.re) (correction a η χ h.X t (h.P p t) i) ≤
      correctionCost a L*η*amp (F.dist a t)^2 :=
  (pnorm_mono _ _ (h.wpos ht.1).le (h.stage ht hp).wk).trans (q.algebraic ht hp i)

lemma spatial_bound (ht : t ∈ h.region) (hp : Atlas.Region a F ρ t p) (i : Channel) :
    pnorm (bigDegree b η) (F.rad b η t.re) (second a η i (velocity a i 0)
      (project (bigDegree b η) (forced a h.X i + correction a η χ h.X t (h.P p t) i))) ≤
      3*L*(L+correctionCost a L)*η*amp (F.dist a t)^4 := by
  have hs := h.stage ht hp
  have hr := hs.range
  have hl := h.level.Lpos
  have hc := correction_nn a L
  have hv : ‖velocity a i 0‖ ≤ 3 := ((velocity_slope h.valid i 0).bound h.valid).trans (by norm_num)
  have hy : correctionCost a L*η*amp (F.dist a t)^2 ≤ correctionCost a L := by
    rw [mul_assoc,hr.ratio]
    exact mul_le_of_le_one_right hc (pow_le_one₀ hr.fp.le hr.f1)
  have hf := (pnorm_add hs.wp.le ..).trans (add_le_add (q.forced_bound ht.1 i)
    ((q.algebraic ht hp i).trans hy))
  apply (second_cost hs.room hv h.level.disk hr.small hs.radius.le hs.spare i hf).trans
  rw [div_eq_mul_inv,← amp_sq hr.rp]
  have hx := h.ep
  have ha := hr.ap
  calc
    _ ≤ 3*L*(η*amp (F.dist a t)^4)*(L+correctionCost a L) := by
      have hh := h.level.cost
      have hj := hr.a_pow (show 2 ≤ 4 by decide)
      have hu := unit_pos h.valid
      have hk := h.level.disk
      unfold spatialFactor at *
      gcongr
    _ = _ := by ring
end Prepared

namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (q : Prepared h)
include q


theorem forcing_bound (ht : t ∈ h.region) (hp : Atlas.Region a F ρ t p) (i : Channel) :
    pnorm (bigDegree b η) (F.rad b η t.re) (Estimates.forcing h p i t) ≤
      forcingCost a b ρ C K L H*η*amp (F.dist a t)^4 := by
  have hs := h.stage ht hp
  have hw := hs.radius.le
  have hv := diagonal_le hs.base hs.range hw h.beta_bound hs.slope (q.algebraic_small ht hp i) i
  have hf := correctionD_size hs.base hs.speed_w hs.range hw h.beta_bound hs.bound
    (fun j => (pnorm_mono _ _ hw hs.wk).trans (q.forced_bound ht.1 j)) i
  have hh := (pnorm_sub hw ..).trans (add_le_add
    ((pnorm_add hw ..).trans (add_le_add hv (q.remainder ht hp i))) hf)
  unfold Estimates.forcing correctedLoad
  dsimp only
  apply (pnorm_add hw ..).trans
  rw [pnorm_scale]
  apply (add_le_add (q.spatial_bound ht hp i) (mul_le_mul
    ((velocity_slope h.valid i 0).bound h.valid) hh (pnorm_nn hw _ _) (by norm_num))).trans_eq
  unfold forcingCost
  ring

end Prepared
end ZeroMode
end DelayedHopf
