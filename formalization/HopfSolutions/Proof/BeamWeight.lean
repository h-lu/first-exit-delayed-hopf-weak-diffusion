module

public import HopfSolutions.Proof.BeamPhase

/-! The shifted Gaussian and its error retain Gaussian decay on bounded multiples of |log η|. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Initial


open Band
variable {a : Data}

lemma exp_diff (x : ℂ) : ‖Complex.exp x - 1‖ ≤ 2*‖x‖*Real.exp ‖x‖ := by
  have hu : 1 ≤ Real.exp ‖x‖ := Real.one_le_exp (norm_nonneg _)
  rcases le_total ‖x‖ 1 with h|h
  · exact (Complex.norm_exp_sub_one_le h).trans (le_mul_of_one_le_right (by positivity) hu)
  refine (norm_sub_le ..).trans ?_
  rw [norm_one,Complex.norm_exp]
  nlinarith [Real.exp_le_exp.mpr (Complex.re_le_norm x)]

lemma absorb_phases {r v u : ℝ} (hr : 0 < r) (hu : u ≤ r*(1+v^2)) :
    Real.exp (-(4*r)*v^2) * (1+v^2) * Real.exp u ≤
      (Real.exp (2*r) / r) * Real.exp (-(2*r)*v^2) := by
  have hv : 1+v^2 ≤ Real.exp (r*(1+v^2)) / r := by
    rw [le_div_iff₀ hr]
    linarith [Real.add_one_le_exp (r*(1+v^2))]
  calc
    _ ≤ Real.exp (-(4*r)*v^2) * (Real.exp (r*(1+v^2)) / r) * Real.exp (r*(1+v^2)) := by
      gcongr
    _ = _ := by
      rw [← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,← Real.exp_add,← Real.exp_add,
        ← Real.exp_add]
      congr 2
      ring

lemma damped_error {w e : ℂ} {r v U d : ℝ} (hr : 0 < r) (hU : 0 ≤ U) (hd : 0 ≤ d)
    (hw : ‖w‖ ≤ U*Real.exp (-(4*r)*v^2))
    (he : ‖e‖ ≤ d*(1+v^2)) (hd' : d ≤ r) :
    ‖w * Complex.exp e‖ ≤ U*(Real.exp (2*r)/r)*Real.exp (-(2*r)*v^2) ∧
    ‖w * Complex.exp e - w‖ ≤ U*(2*d)*(Real.exp (2*r)/r)*Real.exp (-(2*r)*v^2) := by
  have hu := absorb_phases hr (he.trans (mul_le_mul_of_nonneg_right hd' (by positivity)))
  constructor
  · rw [norm_mul,Complex.norm_exp]
    calc
      _ ≤ U*Real.exp (-(4*r)*v^2) * Real.exp ‖e‖ := by gcongr; exact Complex.re_le_norm _
      _ ≤ U*Real.exp (-(4*r)*v^2) * (1+v^2) * Real.exp ‖e‖ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg v))
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hu hU
  · rw [← mul_sub_one,norm_mul]
    calc
      _ ≤ U*Real.exp (-(4*r)*v^2)*(2*(d*(1+v^2))*Real.exp ‖e‖) := by
        apply mul_le_mul hw ((exp_diff e).trans ?_) (norm_nonneg _) (by positivity)
        gcongr
      _ = U*(2*d)*(Real.exp (-(4*r)*v^2)*(1+v^2)*Real.exp ‖e‖) := by ring
      _ ≤ _ := by
        rw [mul_assoc (U*(2*d)) (Real.exp _ / r)]
        exact mul_le_mul_of_nonneg_left hu (by positivity)

def size (a : Data) (z : ℂ) := Real.exp (a.lam*z).re

lemma size_pos (a : Data) (z : ℂ) : 0 < size a z := Real.exp_pos _

lemma beam_estimate (ha : a.Valid) {B : ℝ} (hB : 0 < B) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ z : ℂ, ‖z‖ ≤ B*L η → ∀ j : ℤ,
      ‖beamTrace a η z j‖ ≤ K * Real.sqrt η * size a z * Real.exp (-r * gap a η j ^ 2) ∧
      ‖beamTrace a η z j - (Real.sqrt η:ℂ) * carrierMode a η z j‖ ≤
        K * η * ‖z‖ * Real.sqrt η * size a z * Real.exp (-r * gap a η j ^ 2) := by
  let r := rate a/16
  have hr : 0 < r := by have := rate_pos ha; unfold r; positivity
  obtain ⟨K,hK,h⟩ := correction_weight ha hB
  obtain ⟨U,hU,g⟩ := incident_gauss ha
  let C := U*(Real.exp (2*r)/r)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨2*r,max C (C*(2*K)),by positivity,lt_max_of_lt_left hC,?_⟩
  have hl : Tendsto (fun η : ℝ => K * B * (η * L η)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_eta_L.const_mul (K*B)
  filter_upwards [eta_small,h,g,k_small ha,hl.eventually (ge_mem_nhds hr)]
    with η he hc hg hk hd z hz j
  have hη := he.1
  have hs := size_pos a z
  rw [beam_shift ha hη hk.2.2.1]
  have hw : ‖(Real.sqrt η:ℂ)*carrierMode a η z j‖ ≤
      Real.sqrt η * size a z * U * Real.exp (-(4*r)*gap a η j ^ 2) := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      carrierMode,norm_mul,Complex.norm_exp,show 4*r = rate a/4 by unfold r; ring]
    unfold size
    simp only [mul_assoc]
    gcongr
    exact hg j
  have hu : K * η * ‖z‖ ≤ r := calc
    _ ≤ K * η * (B * L η) := by gcongr
    _ = K * B * (η*L η) := by ring
    _ ≤ r := hd
  obtain ⟨h₁,h₂⟩ := damped_error hr (by positivity) (by positivity) hw (hc z hz j) hu
  constructor
  · refine h₁.trans ?_
    rw [show Real.sqrt η * size a z * U * (Real.exp (2*r)/r) =
      C * Real.sqrt η * size a z by unfold C; ring]
    gcongr
    exact le_max_left _ _
  · refine h₂.trans ?_
    rw [show Real.sqrt η * size a z * U * (2*(K*η*‖z‖)) * (Real.exp (2*r)/r) =
      C*(2*K)*η*‖z‖*Real.sqrt η*size a z by unfold C; ring]
    gcongr
    exact le_max_right _ _

end Initial
end DelayedHopf
