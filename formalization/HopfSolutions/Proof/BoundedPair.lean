module

public import HopfSolutions.Proof.RealPair

/-! The exact saturation barrier and the two boundary locations of the product-time cut. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Carrier


variable {a : Data} {η χ : ℝ} {A : Waves}

lemma lam_inner (a : Data) (z : ℂ) : inner ℝ z (a.lam * z) = a.M * ‖z‖ ^ 2 := by
  rw [Complex.inner,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp [Data.lam,-Complex.ofReal_pow]

lemma power_ode (h : CarrierPair a η χ A) (X : Space) (i : Side) (t : ℝ) :
    HasDerivAt (fun t => ‖A i t X‖^2)
      (2 * (a.M * ‖A i t X‖^2 - ‖A i t X‖^2 * intensity (atSpace A X t) i)) t := by
  have hd : HasDerivAt (fun s => A i s X)
      (a.lam * A i t X + rhs χ (atSpace A X t) i) t := by
    simp only [rhs,atSpace,intensity,neg_mul,← sub_eq_add_neg]
    exact ((h i).2 X).2 t
  have h' := hd.norm_sq
  rw [inner_add_right,lam_inner,show A i t X = atSpace A X t i from rfl,rhs_power] at h'
  simp only [neg_mul,← sub_eq_add_neg] at h'
  exact h'

lemma tends_zero (ha : a.Valid) (h : CarrierPair a η χ A) (X : Space) (i : Side) :
    Tendsto (fun t => ‖A i t X‖) atBot (𝓝 0) := by
  have hh := (tendsto_const_mul_atBot_of_pos ha.M_pos).mpr
    (tendsto_id : Tendsto (fun t : ℝ => t) atBot atBot)
  have he : Tendsto (fun t => ‖factor a t‖) atBot (𝓝 0) := by
    simp_rw [norm_factor]
    exact Real.tendsto_exp_atBot.comp hh
  have ht := he.mul ((h i).2 X).1.norm
  rw [zero_mul] at ht
  apply ht.congr
  intro t
  change ‖factor a t‖ * ‖undo a t * A i t X‖ = _
  rw [← norm_mul,← mul_assoc,factor_undo,one_mul]

lemma saturated (ha : a.Valid) (h : CarrierPair a η χ A) (X : Space) (i : Side) (t : ℝ) :
    ‖A i t X‖^2 ≤ a.M := by
  let G := fun s => Real.exp (2*a.M*s) * (‖A i s X‖^2 - a.M)
  have hg : Antitone G := by
    have h' (s : ℝ) := (((hasDerivAt_id' s).const_mul (2*a.M)).exp).mul
      ((power_ode h X i s).sub_const a.M)
    apply antitone_of_deriv_nonpos
    · exact fun s => (h' s).differentiableAt
    intro s
    have hs := (h' s).deriv
    change deriv ((fun s => Real.exp (2*a.M*s)) * (fun s => ‖A i s X‖^2 - a.M)) s ≤ 0
    rw [hs]
    have hh : ‖A i s X‖^2 ≤ intensity (atSpace A X s) i := intensity_le (atSpace A X s) i
    have hn : 2*a.M * (‖A i s X‖^2-a.M) +
        2*(a.M*‖A i s X‖^2 - ‖A i s X‖^2*intensity (atSpace A X s) i) ≤ 0 := by
      linarith [sq_nonneg (‖A i s X‖^2-a.M),mul_le_mul_of_nonneg_left hh (sq_nonneg ‖A i s X‖)]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (2*a.M*s)).le hn]
  have hh := (tendsto_const_mul_atBot_of_pos (mul_pos zero_lt_two ha.M_pos)).mpr
    (tendsto_id : Tendsto (fun t : ℝ => t) atBot atBot)
  have hG : Tendsto G atBot (𝓝 0) := by
    unfold G
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp hh).mul
      (((tends_zero ha h X i).pow 2).sub_const a.M)
  have h₀ : G t ≤ 0 := ge_of_tendsto hG
    ((eventually_le_atBot t).mono fun _ he => hg he)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h₀ (Real.exp_pos _))

theorem boundedPair (ha : a.Valid) (η χ : ℝ) : BoundedPair a η χ :=
  ⟨unique ha η χ,fun _ h i t X => saturated ha h X i t⟩

lemma cut_times (ha : a.Valid) {T : ℝ} (hT : 0 < T) {x : ℝ}
    (hx : x = Real.log (2*a.M*T)/(2*a.M)) :
    productTime a (x + Complex.I * a.Y) = T ∧
    productTime a (x - Complex.I * a.Y) = T := by
  have hM := mul_pos zero_lt_two ha.M_pos
  have hym : 2*a.M*a.Y = π := by rw [Data.Y,mul_div_cancel₀ _ hM.ne']
  have hy : (2:ℂ)*a.M*(Complex.I*a.Y) = π * Complex.I := by
    conv_rhs => rw [← hym]
    push_cast
    ring
  have he : Complex.exp (2 * (a.M:ℂ) * (x:ℂ)) = 2 * (a.M:ℂ) * T := by
    have hh : Real.exp (2*a.M*x) = 2*a.M*T := by
      rw [hx,mul_div_cancel₀ _ hM.ne',Real.exp_log (mul_pos hM hT)]
    exact_mod_cast congrArg Complex.ofReal hh
  have hM' : (a.M:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.M_pos.ne'
  constructor
  · rw [productTime,mul_add,hy,Complex.exp_add,Complex.exp_pi_mul_I,he]
    field_simp
  · rw [productTime,mul_sub,hy,sub_eq_add_neg,Complex.exp_add,Complex.exp_neg_pi_mul_I,he]
    field_simp

end Carrier
end DelayedHopf
