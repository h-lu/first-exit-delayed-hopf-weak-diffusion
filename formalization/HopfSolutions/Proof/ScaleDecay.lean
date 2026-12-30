module

public import HopfSolutions.Proof.LongLeg

/-! Decay from the apex and uniform smallness to the left of a logarithmic cut. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {b e η A : ℝ} {z : ℂ}

def ramp (a : Data) := a.B*(1-a.p*a.q)/(8*a.c)
def plateauCost (a : Data) := a.B^2/(16*a.c)

lemma ramp_pos (ha : a.Valid) : 0 < ramp a :=
  div_pos (mul_pos ha.B_pos (pq_margin ha)) (mul_pos (by norm_num) ha.c_pos)

lemma plateauCost_pos (ha : a.Valid) : 0 < plateauCost a :=
  div_pos (pow_pos ha.B_pos 2) (mul_pos (by norm_num) ha.c_pos)

lemma phase_ramp (ha : a.Valid) (he : 0 < η) (hb : Opening a η b)
    (hz : z ∈ wedge a b e) (hr : 0 ≤ r a z) :
    2*ramp a * η*(b-z.re) ≤ φ a b-φ a z := by
  rw [phi_base ha hb he,φ,max_eq_left hr,ramp]
  have hc := ha.c_pos
  have hd := sub_nonneg.mpr (wedge_time ha hb.toApex hz).2
  have hi : (1-a.p*a.q)*(b-z.re) ≤ b-a.p-r a z := by linarith only [roof ha hz]
  have hj : a.B/2*η ≤ b-a.p+r a z := by linarith only [hb.lower,hr]
  have hh := mul_le_mul hi hj ((mul_pos (half_pos ha.B_pos) he).le)
    ((mul_nonneg (pq_margin ha).le hd).trans hi)
  field_simp
  linarith only [hh]

lemma phase_flat (ha : a.Valid) (he : 0 < η) (hb : Opening a η b) (hr : r a z ≤ 0) :
    2*plateauCost a * η^2 ≤ φ a b-φ a z := by
  rw [phi_base ha hb he,φ,max_eq_right hr,plateauCost]
  have hc := ha.c_pos
  have hh := pow_le_pow_left₀ ((mul_pos (half_pos ha.B_pos) he).le) hb.lower 2
  field_simp
  linarith only [hh]

lemma decay_ramp (ha : a.Valid) (he : 0 < η) (hb : Opening a η b)
    (hz : z ∈ wedge a b e) (hr : 0 ≤ r a z) (hA : 0 ≤ A)
    (h₁ : 2*A*η ≤ ramp a) :
    exponent a η b A z ≤ -ramp a*(b-z.re)/η^3 := by
  have hp := phase_ramp ha he hb hz hr
  have hd : deltaNu a η b z ≤ 2*(b-z.re) :=
    (min_le_left ..).trans (nu_roof ha hb.toApex hz)
  have hv := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (wedge_time ha hb.toApex hz).2)
  unfold exponent eps
  field_simp
  linarith only [hp,mul_le_mul_of_nonneg_right hv he.le,
    mul_le_mul_of_nonneg_left hd (mul_nonneg hA (sq_nonneg η))]

lemma decay_flat (ha : a.Valid) (he : 0 < η) (hb : Opening a η b)
    (hr : r a z ≤ 0) (hA : 0 ≤ A) (h₁ : A * span a * η ≤ plateauCost a) :
    exponent a η b A z ≤ -plateauCost a/η^2 := by
  have hp := phase_flat ha he hb hr
  have hd : deltaNu a η b z ≤ span a*η := min_le_right ..
  unfold exponent eps
  field_simp
  linarith only [hp,mul_le_mul_of_nonneg_right h₁ (sq_nonneg η),
    mul_le_mul_of_nonneg_left hd (mul_nonneg hA (sq_nonneg η))]

def cutDepth (a : Data) := 4/ramp a
lemma cutDepth_pos (ha : a.Valid) : 0 < cutDepth a := div_pos (by norm_num) (ramp_pos ha)

def cut (a : Data) (η : ℝ) := -(cutDepth a * L η)

lemma small_scale (ha : a.Valid) (hA : 0 ≤ A) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ b e : ℝ, Opening a η b → ∀ z ∈ wedge a b e,
      z.re ≤ b+η^3*cut a η → scale a η b A z ≤ η^4 := by
  have ht : Tendsto (fun η => 2*A*η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using eta_tendsto.const_mul (2*A)
  have hu : Tendsto (fun η => A*span a*η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using eta_tendsto.const_mul (A*span a)
  have hv : Tendsto (fun η => 4*η*(η*L η)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (eta_tendsto.const_mul 4).mul tendsto_eta_L
  filter_upwards [eta_small,ht.eventually (ge_mem_nhds (ramp_pos ha)),
    hu.eventually (ge_mem_nhds (plateauCost_pos ha)),
    hv.eventually (ge_mem_nhds (plateauCost_pos ha))] with η he h₁ h₂ h₃ b e hb z hz hx
  have hη := he.1
  have hh : exponent a η b A z ≤ -4 * L η := by
    rcases le_total 0 (r a z) with hr | hr
    · apply (decay_ramp ha hη hb hz hr hA h₁).trans
      rw [div_le_iff₀ (by positivity)]
      have hm : ramp a * cutDepth a = 4 := mul_div_cancel₀ _ (ramp_pos ha).ne'
      unfold cut at hx
      linarith only [mul_le_mul_of_nonneg_left hx (ramp_pos ha).le,
        congrArg (fun t : ℝ => t*η^3*L η) hm]
    · apply (decay_flat ha hη hb hr hA h₂).trans
      rw [div_le_iff₀ (by positivity)]
      linarith only [h₃]
  rw [scale]
  apply (mul_le_of_le_one_left (Real.exp_pos _).le (Real.sqrt_le_one.mpr he.2.1)).trans
  apply (Real.exp_le_exp.mpr hh).trans_eq
  rw [L_eq,neg_mul_neg,show (4:ℝ) = (4:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hη]

end Contour
end DelayedHopf
