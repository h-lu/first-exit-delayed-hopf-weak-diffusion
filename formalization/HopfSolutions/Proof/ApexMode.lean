module

public import HopfSolutions.Proof.ScaleDecay
public import HopfSolutions.Proof.BeamWeight

/-! Comparison with the actual nearest odd site N and its prescribed analytic forcing. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


open Band
variable {a : Data} {η b H : ℝ}

lemma quadratic_re (ha : a.Valid) (η : ℝ) (z : ℂ) (j : ℤ) :
    (Initial.quad a η j z).re = G a (omega a η j) z / eps η := by
  rw [Initial.quad_re ha,Initial.detune ha]
  unfold G U V
  rw [div_div]
  congr 1
  ring

lemma center_shift (ha : a.Valid) (B : ℝ) :
    ∃ H > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ),
      |a.c*omega a η (N a η)-nu a (slow a η B)| ≤ H*η^2 := by
  obtain ⟨K,hK,h⟩ := slow_gap ha B
  have hc := ha.c_pos
  have hp := ha.p_pos
  have hd := ha.D_pos
  refine ⟨a.c*(4*a.D+1) + a.p*K,by positivity,?_⟩
  filter_upwards [h,eta_small,k_small ha] with η hs he hk
  let x : Site := ⟨η,0,N a η⟩
  have hw : |w a x| ≤ 4*a.D+1 := by
    simpa [m,x] using Initial.detune_weight ha (x := x) he.1 he.2.1 hk.2.1
  have hx : a.c*omega a η (N a η)-nu a (slow a η B) =
      a.c*η^2*w a x-a.p*(slow a η B-a.p-a.B*η) := by
    have ho : omega a η (N a η) = a.p*a.M*η + η^2*w a x :=
      omega_eq ha (x := x) he.1 hk.2.2.1
    rw [ho]
    simp only [nu,Complex.ofReal_re,Complex.ofReal_im,abs_zero,add_zero,Data.B]
    ring
  rw [hx,sub_eq_add_neg]
  apply (abs_add_le ..).trans
  rw [abs_neg,abs_mul,abs_mul a.p,abs_of_pos hp,abs_of_nonneg (mul_nonneg hc.le (sq_nonneg _))]
  linarith only [mul_le_mul_of_nonneg_left hw (mul_nonneg hc.le (sq_nonneg η)),
    mul_le_mul_of_nonneg_left hs hp.le]

lemma base_cost (ha : a.Valid) (he : 0 < η) (hb : Opening a η b)
    (hh : |a.c*omega a η (N a η)-nu a b| ≤ H*η^2) :
    φ a b / eps η ≤ G a (omega a η (N a η)) b / eps η + H^2/(2*a.c) := by
  let o := omega a η (N a η)
  have hc := ha.c_pos
  have hi : (b-a.p)^2 = (U a o b ^ 2 - V o b ^ 2)*a.c + (a.c*o-nu a b)^2 := by
    simp only [U,V,nu,Complex.ofReal_re,Complex.ofReal_im,abs_zero,Data.c]
    ring
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hs
  rw [phi_base ha hb he,G,hi]
  unfold o eps
  field_simp
  linarith only [hs]

lemma size_N (ha : a.Valid) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), 1/4 ≤ Real.sqrt a.D*η^2*(N a η:ℝ) ∧
      Real.sqrt a.D*η^2*(N a η:ℝ) ≤ 2 ∧ 0 < N a η := by
  have hd := Real.sqrt_pos.mpr ha.D_pos
  have hc : Tendsto (fun η => Real.sqrt a.D*η^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (eta_tendsto.pow 2).const_mul (Real.sqrt a.D)
  filter_upwards [eta_small,k_small ha,N_bound ha,
    hc.eventually (ge_mem_nhds (zero_lt_one' ℝ))] with η he hk hn hl
  have ho : |(N a η:ℝ)-k₀ a η| ≤ 1 := odd_distance _
  exact ⟨hn.1,by linarith only [center_eq ha he.1,hl,hk.2.1,
    mul_le_mul_of_nonneg_left (abs_le.mp ho).2 (mul_nonneg hd.le (sq_nonneg η))],hn.2.1⟩

def nSize (a : Data) := 1+2/Real.sqrt a.D

lemma nSize_pos (ha : a.Valid) : 0 < nSize a := by
  have := ha.D_pos
  unfold nSize; positivity

lemma at_N (ha : a.Valid) :
    ∀ᶠ η in 𝓝[>] (0:ℝ),
      η^8*Real.exp (-a.σ*(N a η:ℝ)) ≤ nSize a ^ 4 / a.μ * fhat a (N a η) := by
  have hd := Real.sqrt_pos.mpr ha.D_pos
  have hm := ha.μ_pos
  filter_upwards [eta_small,size_N ha] with η he hn
  have hη := he.1
  have hp : (0:ℝ) < N a η := by exact_mod_cast hn.2.2
  have hu : η^2*(1+(N a η:ℝ)) ≤ nSize a := by
    rw [mul_add,mul_one,nSize]
    refine add_le_add (pow_le_one₀ hη.le he.2.1) ?_
    rw [le_div_iff₀ hd]
    linarith only [hn.2.1]
  have hs := pow_le_pow_left₀ (by positivity) hu 4
  rw [fhat,abs_of_pos hp]
  field_simp
  nlinarith only [hs]


lemma apex_budget (ha : a.Valid) {B : ℝ} (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), η^8 *
      Real.exp (-a.σ*(N a η:ℝ) + φ a (slow a η B) / eps η) ≤ C*Real.sqrt η := by
  obtain ⟨H,hH,hh⟩ := center_shift ha B
  obtain ⟨d,K,hd,hK,h⟩ := Initial.beam_estimate ha hB
  let C := nSize a ^ 4 / a.μ * Real.exp (H^2/(2*a.c)) / Initial.normal
  have hm := ha.μ_pos
  have hs := nSize_pos ha
  have hn := Initial.normal_pos
  have hc : 0 < C := by unfold C; positivity
  have hg := Initial.size_pos a B
  refine ⟨C*K*Initial.size a B,by positivity,?_⟩
  filter_upwards [hh,h,eta_small,size_N ha,at_N ha,opening ha B] with η ht hv he hN hu hb
  have hη := he.1
  have hB' : ‖(B:ℂ)‖ ≤ B*L η := by
    rw [Complex.norm_real,Real.norm_of_nonneg hB.le]
    exact le_mul_of_one_le_right hB.le he.2.2.1
  have h0 : Initial.gap a η (N a η) = 0 := by
    rw [Initial.gap,abs_of_pos (by exact_mod_cast hN.2.2 : 0 < (N a η:ℝ)),sub_self]
  have hh' := (hv (B:ℂ) hB' (N a η)).1
  rw [h0,zero_pow (by decide : 2 ≠ 0),mul_zero,Real.exp_zero,mul_one,
    Initial.beamTrace,Initial.section_real,Initial.gaussianMode,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (ha.fhat_pos _).le,
    Real.norm_of_nonneg hn.le,Complex.norm_exp,quadratic_re ha] at hh'
  rw [Real.exp_add,← mul_assoc]
  refine (mul_le_mul hu (Real.exp_le_exp.mpr (base_cost ha hη hb ht))
    (Real.exp_pos _).le (by have := ha.fhat_pos (N a η); positivity)).trans ?_
  rw [Real.exp_add]
  convert mul_le_mul_of_nonneg_left hh' hc.le using 1
  · unfold C
    field_simp
  · ring

end Contour
end DelayedHopf
