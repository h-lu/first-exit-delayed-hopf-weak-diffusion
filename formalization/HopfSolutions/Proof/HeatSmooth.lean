module

public import HopfSolutions.Proof.HeatClip
public import HopfSolutions.Proof.Wiener

/-! Two iterations of weighted Fourier smoothing for the clipped integral equation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Heat


open Wiener

variable {a : Data} {η K : ℝ} {u F : Trajectory} {d : ℕ}

lemma rho_gain (ha : a.Valid) (j : ℤ) :
    wt j ^ 2 * rho a 1 j ≤ (2+2*a.R)/a.R := by
  have hr := ha.R_pos
  have ht := rate_pos ha zero_lt_one j
  rw [rho,← div_eq_mul_inv,div_le_div_iff₀ ht hr]
  unfold wt rate
  have h : (1 + |(j:ℝ)|)^2 ≤ 2+2*(j:ℝ)^2 := by
    nlinarith [sq_nonneg (1-|(j:ℝ)|),sq_abs (j:ℝ)]
  nlinarith [mul_le_mul_of_nonneg_right h hr.le,sq_nonneg (a.R*j)]

lemma gain (ha : a.Valid) (hη : 0 < η) (hf : Regular a F d) :
    Major a (mode a η F) (d+2) := by
  obtain ⟨B,hB,h⟩ := plain ha hη
  obtain ⟨m,hm,ht⟩ := hf
  let C := (2+2*a.R)/a.R
  refine ⟨_,hm.mul_left (C*B),fun j s hs => ?_⟩
  have hw := pow_pos (wt_pos j) d
  have hu : ∀ r ∈ a.window, ‖coeff j (F r)‖ ≤ m j / wt j^d :=
    fun r hr => (le_div_iff₀ hw).mpr (by rw [mul_comm]; exact ht j r hr)
  have hm' : 0 ≤ m j := (mul_nonneg hw.le (norm_nonneg _)).trans (ht j s hs)
  refine (mul_le_mul_of_nonneg_left (h F j _ hu s hs) (pow_nonneg (wt_pos _).le _)).trans ?_
  calc
    _ = (wt j^2 * rho a 1 j) * B * m j := by rw [pow_add]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (rho_gain ha j) hB.le) hm'

lemma clip_regular (hK : 0 < K) (hu : Regular a u d) :
    Regular a (clip K ∘ u) d := by
  obtain ⟨m,hm,h⟩ := hu
  refine ⟨m,hm,fun j s hs => ?_⟩
  have e : coeff j ((clip K ∘ u) s) = factor K (u s) • coeff j (u s) :=
    map_smul ((coeff j).restrictScalars ℝ) _ _
  change wt j^d * ‖coeff j ((clip K ∘ u) s)‖ ≤ _
  rw [e,norm_smul,Real.norm_of_nonneg (factor_pos hK _).le]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
    (factor_le hK _)) (pow_nonneg (wt_pos _).le _)).trans (h j s hs)

lemma regular_cut (ha : a.Valid) (η : ℝ) (b : ℂ) (hK : 0 < K) (hu : Regular a u d) :
    Regular a (cut ha η b K ∘ u) d := by
  have h1 := Major.mul_const ((clip_regular hK hu).cubic ha) b
  have h2 := (Wiener.source ha d).mul_const ((η:ℂ)^2)
  refine ((h1.add h2).mul_const ((eps η : ℂ)⁻¹)).congr ?_
  intro s _
  funext j
  change (eps η : ℂ)⁻¹ * (b * coeff j (cubicProfile (clip K (u s))) +
    (η:ℂ)^2 * fhat a j) = coeff j (reaction ha η b (clip K (u s)))
  rw [reaction_coeff,div_eq_inv_mul]

variable {b : ℂ} {ha : a.Valid}

lemma Sol.data_cont (hK : 0 < K) (hu : Sol a η (cut ha η b K) u) :
    Continuous (cut ha η b K ∘ u) := by
  obtain ⟨_,hl⟩ := cut_lip ha η b hK
  exact hl.continuous.comp hu.1

lemma Sol.coefficients {G : Profile → Profile} (ha : a.Valid) (hη : 0 < η)
    (hu : Sol a η G u) (hc : Continuous (G ∘ u)) :
    EqOn (mode a η (G ∘ u)) (coeffs u) a.window := by
  intro s hs
  rw [coeffs, hu.2 hs]
  exact (synth_coeff (mode_summable ha hη hc hs)).symm

lemma Sol.regular (hη : 0 < η) (hK : 0 < K) (hu : Sol a η (cut ha η b K) u) (d : ℕ) :
    Regular a u d := by
  have hc := hu.data_cont hK
  have he := hu.coefficients ha hη hc
  induction d with
  | zero =>
    obtain ⟨m,hm,hb⟩ := regular0 ha hη hc
    refine Major.congr (f := mode a η (cut ha η b K ∘ u)) ?_ he
    exact ⟨m,hm,fun j s hs => by simpa using hb j s hs⟩
  | succ d ih =>
    exact ((gain ha hη (regular_cut ha η b hK ih)).mono (Nat.le_succ _)).congr he


lemma dt_eq (ha : a.Valid) (hη : 0 < η) (F : Trajectory) (s : ℝ) (j : ℤ) :
    dt a η F s j =
      (((s:ℂ) - Complex.I) / eps η * mode a η F s j +
        (-(a.R - Complex.I * a.D)) * ((j:ℂ)^2 * mode a η F s j)) + coeff j (F s) := by
  have he := Complex.ofReal_ne_zero.mpr (eps_pos hη).ne'
  rw [dt,linear_exponent ha]
  field_simp
  ring

lemma dt_major (ha : a.Valid) (hη : 0 < η) (hf : Regular a F d) :
    Major a (dt a η F) d := by
  have hh := gain ha hη hf
  have hm := hh.mono (show d ≤ d+2 by omega)
  let C := (a.T+3)/eps η
  have hb : ∀ _j : ℤ, ∀ s ∈ a.window, ‖((s:ℂ)-Complex.I)/eps η‖ ≤ C := by
    intro _ s hs
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (eps_pos hη).le]
    apply div_le_div_of_nonneg_right _ (eps_pos hη).le
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I]
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith [ha.p_lt_one,ha.T_pos,hs.1,hs.2]
  have h1 := hm.mul (b := fun s _ => ((s:ℂ)-Complex.I)/eps η) hb
  have h2 := hh.derive.mul_const (-(a.R-Complex.I*a.D))
  exact ((h1.add h2).add hf).congr (fun s _ => funext fun j => (dt_eq ha hη F s j).symm)

lemma synth_dt {f g : Family} (hf : Major a f d) (hg : Major a g d)
    (hd : ∀ j s, HasDerivAt (fun t => f t j) (g s j) s)
    {s : ℝ} (hs : s ∈ Ioo (-a.T) (a.p+1)) :
    HasDerivAt (fun t => synth (f t)) (synth (g s)) s := by
  obtain ⟨m,hm,hb⟩ := hg.mono (Nat.zero_le d)
  refine synth_time hs (hf.summable (mem_Icc_of_Ioo hs)) hm
    (fun j t _ => hd j t) fun j t ht => ?_
  simpa using hb j t (mem_Icc_of_Ioo ht)

lemma dt_grad (hc : Continuous F) (a : Data) (η : ℝ) (j : ℤ) (s : ℝ) :
    HasDerivAt (fun t => grad (mode a η F t) j) (grad (dt a η F s) j) s :=
  (deriv_mode hc a η s j).const_mul _

lemma physical_rhs (ha : a.Valid) (hη : 0 < η) (hf : Regular a F 0)
    {s : ℝ} (hs : s ∈ a.window) (x : Space) :
    (eps η:ℂ) * synth (dt a η F s) x =
      ((s:ℂ)-Complex.I) * apply a η F s x + eps η * (a.R - Complex.I*a.D) *
        synth (grad (grad (mode a η F s))) x + eps η * F s x := by
  have hm := gain ha hη hf
  have hd := (dt_major ha hη hf).summable hs
  have hf' := hf.summable hs
  have hsrc : HasSum (fun j => coeff j (F s) * fourier j x) (F s x) :=
    ContinuousMap.hasSum_apply (hasSum_fourier_series_of_summable hf') x
  have lhs := (synth_point hd x).mul_left (eps η : ℂ)
  have rhs := (((synth_point (hm.summable hs) x).mul_left ((s:ℂ) - Complex.I)).add
    ((synth_point (hm.grad.grad.summable hs) x).mul_left ((eps η : ℂ) *
      (a.R - Complex.I*a.D)))).add (hsrc.mul_left (eps η : ℂ))
  refine lhs.unique (rhs.congr_fun fun j => ?_)
  have he := Complex.ofReal_ne_zero.mpr (eps_pos hη).ne'
  rw [dt_eq ha hη,grad_two]
  field_simp

end Heat
end DelayedHopf
