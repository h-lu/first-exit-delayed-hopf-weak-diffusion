module

public import HopfSolutions.Proof.Transient

/-! Resolution of the forced low modes with an error summable on a fixed spatial strip. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Initial


variable {a : Data} {η : ℝ} {s : ℂ} {j : ℤ}

def poly (j : ℤ) := 1 + (j:ℝ)^2

lemma poly_one (j : ℤ) : 1 ≤ poly j := le_add_of_nonneg_right (sq_nonneg _)

lemma Λ_pos (_ha : a.Valid) : 0 < ‖a.Λ‖ := by
  rw [norm_pos_iff]
  exact Data.Valid.Λ_ne

lemma divisor (ha : a.Valid) (he : 0 < η) (he1 : η ≤ 1) (hs : near a η s)
    (j : ℤ) : ‖s - zeta a η j - a.Λ‖ ≤
      (2*a.B + ‖(a.R:ℂ)-Complex.I*a.D‖) * (η * poly j) := by
  let L₀ := (a.R:ℂ)-Complex.I*a.D
  rw [ha.zeta_eq,Data.Λ,show s - (Complex.I + eps η * L₀ * (j:ℂ)^2) -
    ((a.p:ℂ)-Complex.I) = s-(a.p:ℂ) - eps η * L₀ * (j:ℂ)^2 by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_intCast,sq_abs,Complex.norm_real,
    Real.norm_of_nonneg (eps_pos he).le,add_mul]
  refine add_le_add (hs.2.2.1.trans ?_) ?_
  · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right he.le (poly_one _))
      (mul_pos zero_lt_two ha.B_pos).le
  have h : eps η ≤ η := by
    simpa [eps] using (pow_le_pow_of_le_one he.le he1 (by decide : 1 ≤ 4))
  rw [mul_comm (eps η),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul h (le_add_of_nonneg_left zero_le_one) (sq_nonneg _) he.le) (norm_nonneg _)

def lowConst (a : Data) :=
  (2/a.p)^2 + (2*a.B + ‖(a.R:ℂ)-Complex.I*a.D‖)/(a.p/2 * ‖a.Λ‖)

lemma low_forced (ha : a.Valid) (he : 0 < η) (he1 : η ≤ 1) (hs : near a η s)
    (hj : a.R*eps η*(j:ℝ)^2 ≤ a.p/2) :
    ‖half (arg a η j s) - (η:ℂ)^2 / a.Λ‖ ≤ lowConst a * (η^3 * poly j) := by
  let Z := s-zeta a η j
  have hp := ha.p_pos
  have hl := Λ_pos ha
  have hz : a.p/2 ≤ Z.re := by
    rw [show Z = s-zeta a η j by rfl,Complex.sub_re,zeta_re' ha]
    linarith [hs.1.1]
  have hz' := hz.trans (Complex.re_le_norm Z)
  have hn := norm_pos_iff.mp ((half_pos hp).trans_le hz')
  have ha' : a.p/2/η^2 ≤ (arg a η j s).re := by
    rw [arg,← Complex.ofReal_pow,Complex.div_ofReal_re]
    exact div_le_div_of_nonneg_right hz (sq_nonneg _)
  have ht : 0 < a.p/2/η^2 := by positivity
  have hL := norm_pos_iff.mp hl
  rw [lowConst,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (arg a η j s)⁻¹ _).trans (add_le_add ?_ ?_)
  · refine (half_error (ht.trans_le ha')).trans ?_
    calc
      _ ≤ ((a.p/2/η^2)^2)⁻¹ := by
        rw [← one_div,← one_div]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ht.le ha' 2)
      _ = (2/a.p)^2 * (η^3*η) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (he1.trans (poly_one _)) (by positivity)) (sq_nonneg _)
  have hu : (arg a η j s)⁻¹-(η:ℂ)^2/a.Λ = (η:ℂ)^2 * (-(Z-a.Λ)) / (Z*a.Λ) := by
    change ((Z / (η:ℂ)^2)⁻¹ - _) = _
    rw [inv_div]
    field_simp
    ring
  rw [hu,norm_div,norm_mul,norm_neg,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg he.le]
  calc
    _ ≤ η^2 * ((2*a.B+‖(a.R:ℂ)-Complex.I*a.D‖) * (η*poly j)) / (a.p/2*‖a.Λ‖) :=
      div_le_div₀ (by have := ha.B_pos; have := poly_one j; positivity)
        (mul_le_mul_of_nonneg_left (divisor ha he he1 hs j) (sq_nonneg _))
        (by positivity) (mul_le_mul_of_nonneg_right hz' hl.le)
    _ = _ := by ring


lemma forced (ha : a.Valid) :
    ∃ C > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1, ∀ s, near a η s → ∀ j,
      ‖half (arg a η j s) - (η:ℂ)^2/a.Λ‖ ≤ C*(η^3*poly j) := by
  let A := normal/2+normal+1/‖a.Λ‖
  let B := A*(2*a.R/a.p)
  have hp := ha.p_pos
  have hr := ha.R_pos
  have hl := Λ_pos ha
  have hn := normal_pos
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨max (lowConst a) B,hB.trans_le (le_max_right _ _),fun η hη s hs j => ?_⟩
  have he := hη.1
  have h1 := hη.2
  have hu := zero_lt_one.trans_le (poly_one j)
  rcases le_total (a.R*eps η*(j:ℝ)^2) (a.p/2) with hj|hj
  · exact (low_forced ha he h1 hs hj).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity))
  have hd : (a.p/2) ≤ a.R*(η^3*poly j) := by
    refine hj.trans ?_
    rw [mul_assoc a.R]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (pow_le_pow_of_le_one he.le h1 (by decide : 3 ≤ 4)) (le_add_of_nonneg_left zero_le_one)
      (sq_nonneg _) (by positivity)) hr.le
  calc
    _ ≤ A := by
      refine (norm_sub_le _ _).trans (add_le_add (half_all ha he hs j) ?_)
      rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg he.le]
      exact div_le_div_of_nonneg_right (pow_le_one₀ he.le h1) hl.le
    _ ≤ B*(η^3*poly j) := by
      unfold B
      rw [mul_assoc]
      apply le_mul_of_one_le_right hA.le
      rw [div_mul_eq_mul_div,le_div_iff₀ hp]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)


lemma poly_decay (ha : a.Valid) (j : ℤ) :
    poly j * fhat a j ≤ a.μ * Real.exp (-a.σ * |(j:ℝ)|) := by
  have hz := ha.μ_pos
  have h1 : 1 ≤ 1+|(j:ℝ)| := le_add_of_nonneg_right (abs_nonneg _)
  rw [fhat,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (poly j)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (pow_le_pow_right₀ h1 (by decide : 2 ≤ 4))
  unfold poly
  nlinarith [sq_abs (j:ℝ),abs_nonneg (j:ℝ)]

lemma mode_estimate (ha : a.Valid) (B : ℝ) :
    ∃ K > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ z : ℂ, ‖z‖ ≤ B*L η → ∀ j : ℤ,
      ‖linearTrace a η z j - beamTrace a η z j + (η:ℂ)^2 * (fhat a j/a.Λ : ℂ)‖ ≤
        K * η^3 * Real.exp (-a.σ * |(j:ℝ)|) := by
  let D := normal/2 * (4/(a.T^2-1))
  have ht : 0 < a.T^2-1 := by nlinarith [ha.one_lt_T]
  have hD : 0 < D := by have := normal_pos; unfold D; positivity
  obtain ⟨C,hC,h⟩ := forced ha
  have hμ := ha.μ_pos
  refine ⟨(C+D)*a.μ,by positivity,?_⟩
  filter_upwards [eta_small,near_section ha B] with η he hs z hz j
  let s := sectionTime a η z
  have hη := he.1
  have hx := hs z hz
  have hu : η^4 ≤ η^3*poly j := (pow_le_pow_of_le_one hη.le he.2.1
    (by decide : 3 ≤ 4)).trans (le_mul_of_one_le_right (by positivity) (poly_one _))
  unfold linearTrace beamTrace
  rw [split,show -(fhat a j:ℂ)*(half (arg a η j s)+past a η j s) +
    (η:ℂ)^2*(fhat a j/a.Λ:ℂ) =
    -(fhat a j:ℂ)*((half (arg a η j s) - (η:ℂ)^2/a.Λ) + past a η j s) by ring]
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (ha.fhat_pos _).le]
  calc
    _ ≤ fhat a j * (C*(η^3*poly j)+D*(η^3*poly j)) :=
      mul_le_mul_of_nonneg_left (norm_add_le_of_le (h η ⟨hη,he.2.1⟩ s hx j)
        ((past_bound ha hη hx j).trans (mul_le_mul_of_nonneg_left hu hD.le))) (ha.fhat_pos _).le
    _ = ((C+D)*η^3)*(poly j*fhat a j) := by ring
    _ ≤ ((C+D)*η^3)*(a.μ*Real.exp (-a.σ*|(j:ℝ)|)) :=
      mul_le_mul_of_nonneg_left (poly_decay ha j) (by positivity)
    _ = _ := by ring

end Initial
end DelayedHopf
