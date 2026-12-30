module

public import HopfSolutions.Proof.HeatWeight

/-! Scalar inhomogeneous solutions and the gain of two derivatives from a time-uniform majorant. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Heat


variable {a : Data} {η k : ℝ} {F : Trajectory}

def mode (a : Data) (η : ℝ) (F : Trajectory) (s : ℝ) (j : ℤ) : ℂ :=
  ∫ r in -a.T..s, kernel a η j s r * coeff j (F r)

def dt (a : Data) (η : ℝ) (F : Trajectory) (s : ℝ) (j : ℤ) : ℂ :=
  ((s:ℂ) - zeta a η j) / eps η * mode a η F s j + coeff j (F s)

@[simp] lemma mode_start (a : Data) (η : ℝ) (F : Trajectory) (j : ℤ) :
    mode a η F (-a.T) j = 0 := by simp [mode]

lemma deriv_mode (hc : Continuous F) (a : Data) (η s : ℝ) (j : ℤ) :
    HasDerivAt (fun t => mode a η F t j) (dt a η F s j) s := by
  let f := fun r => Complex.exp (-phase a η j r) * coeff j (F r)
  have he : ∀ t, mode a η F t j = Complex.exp (phase a η j t) * ∫ r in -a.T..t, f r := by
    intro t
    rw [mode,← intervalIntegral.integral_const_mul]
    simp only [f,kernel_eq,sub_eq_add_neg,Complex.exp_add,mul_assoc]
  have hf : Continuous f :=
    (continuous_iff_continuousAt.mpr fun r => (phase_deriv a η j r).neg.cexp.continuousAt).mul
      ((coeff j).continuous.comp hc)
  have hd := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (-a.T) s)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  simp_rw [dt,he]
  convert ((phase_deriv a η j s).cexp.mul hd) using 1
  simp only [f,Complex.exp_neg]
  have := Complex.exp_ne_zero (phase a η j s)
  field_simp

lemma mode_sub {G : Trajectory} (hc : Continuous F) (hd : Continuous G)
    (a : Data) (η s : ℝ) (j : ℤ) :
    mode a η (F - G) s j = mode a η F s j - mode a η G s j := by
  have hh : Continuous (kernel a η j s) :=
    continuous_iff_continuousAt.mpr fun r => (kernel_right a η j s r).continuousAt
  simp only [mode, Pi.sub_apply,map_sub,mul_sub]
  exact intervalIntegral.integral_sub
    ((hh.mul ((coeff j).continuous.comp hc)).intervalIntegrable _ _)
    ((hh.mul ((coeff j).continuous.comp hd)).intervalIntegrable _ _)

lemma mode_weight (ha : a.Valid) (hη : 0 < η) (hk : 0 < k)
    {s M : ℝ} (j : ℤ) (hs : s ∈ a.window)
    (hb : ∀ r ∈ a.window, scale (slope a η k) r * ‖coeff j (F r)‖ ≤ M) :
    scale (slope a η k) s * ‖mode a η F s j‖ ≤ rho a k j * M := by
  let b := slope a η k
  let q := rate a k j
  have hb' := scale_pos b s
  have hm : 0 ≤ M := (mul_nonneg hb'.le (norm_nonneg _)).trans (hb s hs)
  rw [mul_comm,← le_div_iff₀ hb']
  unfold mode
  let g (r : ℝ) := Real.exp (q*(r-s))*M / scale b s
  have hg : Continuous g := by unfold g; fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le hs.1
    (Eventually.of_forall fun r hr => ?_) (hg.intervalIntegrable _ _)).trans ?_
  · have hi := hb r ⟨hr.1.le,hr.2.trans hs.2⟩
    dsimp only [g]
    rw [norm_mul,le_div_iff₀ hb',mul_comm _ (scale b s),← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (weighted_kernel ha hη k j hr.2 hs) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le
  · dsimp only [g]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_mul_const]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (int_exp (rate_pos ha hk j) _ _) hm) hb'.le


lemma scale_anti (ha : a.Valid) (hη : 0 < η) (hk : 0 < k) :
    Antitone (scale (slope a η k)) := by
  have hp := ha.p_pos
  have he := eps_pos hη
  have h : 0 ≤ slope a η k := by unfold slope; positivity
  intro x y hxy
  unfold scale
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr h))

lemma plain (ha : a.Valid) (hη : 0 < η) :
    ∃ B > (0:ℝ), ∀ F : Trajectory, ∀ j : ℤ, ∀ M : ℝ,
    (∀ s ∈ a.window, ‖coeff j (F s)‖ ≤ M) →
      ∀ s ∈ a.window, ‖mode a η F s j‖ ≤ rho a 1 j * (B*M) := by
  let b := slope a η 1
  have hl := scale_pos b (a.p+1)
  have hr := scale_pos b (-a.T)
  have hm := scale_anti ha hη zero_lt_one
  refine ⟨scale b (-a.T) / scale b (a.p+1),div_pos hr hl,fun H j M h s hs => ?_⟩
  have hu : ∀ r ∈ a.window, scale b r * ‖coeff j (H r)‖ ≤ scale b (-a.T)*M :=
    fun r hR => mul_le_mul (hm hR.1) (h _ hR) (norm_nonneg _) hr.le
  have hh := mode_weight ha hη zero_lt_one j hs hu
  apply le_of_mul_le_mul_left _ hl
  refine ((mul_le_mul_of_nonneg_right (hm hs.2) (norm_nonneg _)).trans hh).trans_eq ?_
  dsimp only [b]
  have := (scale_pos (slope a η 1) (a.p+1)).ne'
  field_simp

lemma regular0 (ha : a.Valid) (hη : 0 < η) (hc : Continuous F) :
    ∃ m : ℤ → ℝ, Summable m ∧ ∀ j, ∀ s ∈ a.window, ‖mode a η F s j‖ ≤ m j := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn : ContinuousOn F a.window)
  obtain ⟨B,_,hB⟩ := plain ha hη
  exact ⟨_, (rho_sum ha zero_lt_one).mul_right (B*M),
    fun j => hB F j M (fun s hs => (coeff_le (F s) j).trans (hM s hs))⟩

def apply (a : Data) (η : ℝ) (F : Trajectory) : Trajectory :=
  fun s => synth (mode a η F s)

lemma mode_summable (ha : a.Valid) (hη : 0 < η) (hc : Continuous F) {s : ℝ}
    (hs : s ∈ a.window) : Summable (mode a η F s) := by
  obtain ⟨m,h,hb⟩ := regular0 ha hη hc
  exact h.of_norm_bounded fun j => hb j s hs

lemma continuousOn_apply (ha : a.Valid) (hη : 0 < η) (hc : Continuous F) :
    ContinuousOn (apply a η F) a.window := by
  obtain ⟨m,h,hb⟩ := regular0 ha hη hc
  exact synth_cont (fun j s _ => (deriv_mode hc a η s j).continuousAt.continuousWithinAt) h hb

lemma apply_weight (ha : a.Valid) (hη : 0 < η) (hk : 0 < k)
    {s M : ℝ} (hs : s ∈ a.window)
    (hb : ∀ r ∈ a.window, scale (slope a η k) r * ‖F r‖ ≤ M) :
    scale (slope a η k) s * ‖apply a η F s‖ ≤ (∑' j, rho a k j) * M := by
  let b := slope a η k
  have ht := scale_pos b s
  rw [mul_comm,← le_div_iff₀ ht,← tsum_mul_right,← tsum_div_const]
  have hu := ((rho_sum ha hk).mul_right M).div_const (scale b s)
  have hh : ∀ j, ‖mode a η F s j • (fourier j : Profile)‖ ≤ rho a k j*M / scale b s := by
    intro j
    rw [norm_smul,fourier_norm,mul_one,le_div_iff₀ ht,mul_comm]
    exact mode_weight ha hη hk j hs fun r hr =>
      (mul_le_mul_of_nonneg_left (coeff_le _ _) (scale_pos _ _).le).trans (hb r hr)
  have hh' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hh hu
  exact (norm_tsum_le_tsum_norm hh').trans (hh'.tsum_le_tsum hh hu)

end Heat
end DelayedHopf
