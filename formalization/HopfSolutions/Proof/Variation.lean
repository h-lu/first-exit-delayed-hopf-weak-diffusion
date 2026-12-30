module

public import HopfSolutions.Proof.BandIndices

/-! After removal of the complex carrier growth the coefficients vary at speed O(η) with a summable majorant. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band
variable {a : Data} {C : ℝ}


def Z (a : Data) (x : Site) : ℂ := tilt a x - Complex.I * w a x

lemma slope (ha : a.Valid) {x : Site} (he : 0 < x.η)
    (hk : k a x.η ^ 2 = 1 - a.p * a.M * x.η) :
    (slow a x.η x.t : ℂ) - zeta a x.η x.j =
      x.η * a.lam + (x.η : ℂ)^2 * Z a x := by
  apply Complex.ext
  · simp [Data.lam, Z, real_part ha he hk, ← Complex.ofReal_pow]
    ring
  · have hi : (zeta a x.η x.j).im = omega a x.η x.j := by simp [zeta]
    simp [hi,Data.lam,Z, omega_eq ha he hk, ← Complex.ofReal_pow]
    ring

lemma slow_deriv (a : Data) (η t : ℝ) : HasDerivAt (slow a η) (η ^ 3) t := by
  unfold slow
  simpa only [mul_one] using
    (((hasDerivAt_id' t).const_mul (η ^ 3)).const_add (s₀ a η))

lemma F_deriv (ha : a.Valid) {x : Site} (he : 0 < x.η)
    (hk : k a x.η ^ 2 = 1 - a.p * a.M * x.η) :
    HasDerivAt (fun t => F a x.η t x.j)
      ((x.η : ℂ) * Z a x * F a x.η x.t x.j) x.t := by
  have hd := (phase_deriv a x.η x.j (slow a x.η x.t)).scomp x.t (slow_deriv a x.η x.t)
  have hn := hd.cexp.const_mul ((Real.sqrt (2*π/x.η) * fhat a x.j : ℝ) : ℂ)
  have hx := ((hasDerivAt_id' x.t).ofReal_comp.const_mul (-a.lam)).cexp
  have hs := slope ha he hk
  have hu : x.η ^ 3 • (((slow a x.η x.t : ℂ) - zeta a x.η x.j) / eps x.η) =
      a.lam + x.η * Z a x := by
    rw [Complex.real_smul,hs,eps]
    have : (x.η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
    push_cast
    field_simp
  convert hx.mul hn using 1
  · rfl
  rw [hu]
  unfold F incidentCoeff phase
  simp only [Function.comp_apply, Complex.ofReal_one]
  ring

lemma Z_slow (ha : a.Valid) (C : ℝ) :
    Slow (run a C) (m a) (fun x => ‖Z a x‖) := by
  apply ((tilt_near ha C).now.abs.add (w_near ha C).now.abs).mono
  refine Eventually.of_forall fun x => ?_
  rw [abs_of_nonneg (norm_nonneg _),Z]
  convert norm_sub_le (tilt a x : ℂ) (Complex.I * w a x) using 1
  simp [Complex.norm_real]

lemma F_speed (ha : a.Valid) (C : ℝ) :
    ∃ K > (0 : ℝ), ∀ᶠ x in run a C,
      ‖(x.η:ℂ) * Z a x * F a x.η x.t x.j‖ ≤
        K * x.η * weight (m a) (-(rate a/8)) x := by
  obtain ⟨U,hU,hu⟩ := F_upper ha C
  have hr := rate_pos ha
  obtain ⟨V,hV,hv⟩ := (Z_slow ha C).damped (by positivity : 0 < rate a/4)
  refine ⟨U * V,by positivity,?_⟩
  filter_upwards [hu,hv,δ_small a C] with x h₁ h₂ he
  rw [abs_of_nonneg (norm_nonneg _),show rate a/4/2 = rate a/8 by ring] at h₂
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg he.1.le]
  apply (mul_le_mul_of_nonneg_left h₁ (mul_nonneg he.1.le (norm_nonneg _))).trans
  linarith only [mul_le_mul_of_nonneg_left h₂ (mul_pos he.1 hU).le]

lemma F_lip (ha : a.Valid) (C : ℝ) :
    ∃ K > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ t ∈ Icc 0 (linCenter a η + C), ∀ u ∈ Icc 0 (linCenter a η + C),
      ∀ s : Side, ∀ i ∈ offsets a η,
      ‖F a η t (s.sign * N a η + i) - F a η u (s.sign * N a η + i)‖ ≤
        K * η * |t-u| * G (rate a/8) i := by
  obtain ⟨K,hK,h⟩ := F_speed ha C
  refine ⟨K,hK,?_⟩
  filter_upwards [uniform.mp h, eta_small,k_small ha] with η hw he hk t ht u hu s i hi
  have aux (n : ℤ) (hn : 0 ≤ N a η + n) :
      ‖F a η t (N a η+n) - F a η u (N a η+n)‖ ≤ K * η * |t-u| * G (rate a/8) n := by
    let j := N a η + n
    let f' := fun w : ℝ => (η:ℂ) * Z a ⟨η,w,j⟩ * F a η w j
    rw [mul_right_comm, ← Real.norm_eq_abs]
    apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := f')
      (s := Icc 0 (linCenter a η + C)) (f := fun t => F a η t j) _ _ (convex_Icc _ _) hu ht
    · exact fun w _ => (F_deriv ha (x := ⟨η,w,j⟩) he.1 hk.2.2.1).hasDerivWithinAt
    · intro w hw'
      have h' := hw w hw' _ hn
      rw [translate_weight] at h'
      exact h'
  cases s with
  | plus => rw [Side.sign,one_mul]; exact aux i (pos_offset hi).le
  | minus =>
    rw [Side.sign,neg_one_mul,show -N a η + i = -(N a η + -i) by omega,F_even,F_even a η u]
    simpa only [G_neg] using aux (-i) (by have := (abs_offset hi).2; omega)

end Band
end DelayedHopf
