module

public import HopfSolutions.Proof.BranchSmall

/-! Transport of the principal amplitude power between the two gaps. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Branch

open Hyperbolic Slit Carrier

variable {a : Data} {η χ χ₀ c B T b x P Q : ℝ} {z w v : ℂ} {i : Side} {u : State}

variable {X : Space} {A : Waves} {W : Space → Factors} {F G : Factors} {δ : ℝ}

open DiskFlow Taylor
variable {k K r R H s l : ℝ} {p q : ℂ} {α β' : ℂ → ℂ} {j : Channel}

open Passage
variable {R₀ θ A₀ D ε : ℝ} {f g : ℝ → ℂ} {t d : ℂ}


lemma Cone.logs (h : Cone a r z) (hv : ‖v-z‖ ≤ a.p/8*r) (hw : ‖w-z‖ ≤ a.p/8*r) :
    ‖Complex.log w - Complex.log v‖ ≤ (2/r)*‖w-v‖ := by
  let S := Metric.closedBall z (a.p/8*r)
  have he (d : ℂ) (hd : d ∈ S) : HasDerivAt Complex.log d⁻¹ d ∧ ‖d⁻¹‖ ≤ 2/r := by
    have hu := h.safe (by rwa [← dist_eq_norm] : ‖d-z‖ ≤ a.p/8*r)
    refine ⟨Complex.hasDerivAt_log hu.1,?_⟩
    rw [norm_inv,← one_div,div_le_div_iff₀ ((half_pos h.pos).trans_le hu.2.2.1) h.pos]
    linarith [hu.2.2.1]
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun v hu => (he v hu).1.differentiableAt)
    (fun v hu => by rw [(he v hu).1.deriv]; exact (he v hu).2) (convex_closedBall ..)
    (by rwa [← dist_eq_norm] at hv) (by rwa [← dist_eq_norm] at hw)

lemma shifted_small (h : Cone a r z) (he : 0 < η) (hr : η ≤ r) (hg : |gammaShift a χ| ≤ H)
    (hs : 8*H*Real.sqrt (η/r) ≤ a.p/16)
    (hv : ‖v-z‖ ≤ a.p/16*r) :
    ‖shiftedD a η χ v - z‖ ≤ a.p/8*r := by
  have h0 := mul_pos h.valid.p_pos h.pos
  have ht := shift_size h he hr hg (hv.trans (by linarith))
  exact (norm_sub_le_norm_sub_add_norm_sub _ v _).trans
    (by linarith [mul_le_mul_of_nonneg_right hs h.pos.le])

def logShift (a : Data) (η χ : ℝ) (v : ℂ) :=
  Complex.log (shiftedD a η χ v) - Complex.log v

lemma move_log (h : Cone a r z) (he : 0 < η) (hr : η ≤ r) (hg : |gammaShift a χ| ≤ H)
    (hs : 8*H*Real.sqrt (η/r) ≤ a.p/16) (hf : Disk R (a.p/16*r) (fun x => f x-z)) :
    Disk R (16*H*Real.sqrt (η/r)) (fun x => logShift a η χ (f x)) := by
  apply hf.shift (f := f) (φ := logShift a η χ)
  intro w hw
  have hv := hw.trans (show a.p/16*r ≤ a.p/8*r by linarith [mul_pos h.valid.p_pos h.pos])
  have hu := shifted_small h he hr hg hs hw
  have hl := Geometry.log_analytic (h.safe hv).1
  have ha : AnalyticAt ℂ (shiftedD a η χ) w := by unfold shiftedD; fun_prop
  refine ⟨((Geometry.log_analytic (h.safe hu).1).comp (f := shiftedD a η χ) ha).sub hl,?_⟩
  apply (h.logs hv hu).trans
  apply (mul_le_mul_of_nonneg_left (shift_size h he hr hg hv) (div_nonneg zero_le_two h.pos.le)).trans_eq
  have := h.pos
  field_simp
  ring

lemma power_shift (h : Cone a r z) (he : 0 < η) (hr : η ≤ r) (hg : |gammaShift a χ| ≤ H)
    (hs : 8*H*Real.sqrt (η/r) ≤ a.p/16)
    (hv : ‖v-z‖ ≤ a.p/16*r) (j : Channel) (i : Side) (Y : Space) :
    diagonal a η χ Y (shiftedD a η χ v) j i =
    diagonal a η χ Y v j i * Complex.exp ((-j.coeff (beta χ)/2)*logShift a η χ v) := by
  have hv' := hv.trans (show a.p/16*r ≤ a.p/8*r by linarith [mul_pos h.valid.p_pos h.pos])
  have ht := Complex.slitPlane_ne_zero (h.safe hv').1
  have ht' := Complex.slitPlane_ne_zero (h.safe (shifted_small h he hr hg hs hv)).1
  have hm (d : ℂ) (hn : d ≠ 0) := pow_expand hn χ j
  simp only [powFactor] at hm
  unfold diagonal
  dsimp only
  rw [hm _ ht,hm _ ht',mul_assoc _ (Complex.exp _),← Complex.exp_add]
  unfold logShift
  congr 2
  ring

end Branch
end DelayedHopf
