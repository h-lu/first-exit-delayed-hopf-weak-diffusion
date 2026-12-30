module

public import HopfSolutions.Proof.Fundamental

/-! Matching the linear solution on the logarithmic region while retaining both the slow source and the incoming carrier factor. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open DiskFlow Initial Cells
variable {a : Data} {η χ h r C b p B e : ℝ} {U : Pair} {t : ℂ}

def shape (a : Data) (η r : ℝ) (j : ℤ) := Real.exp (-(8*r)*|Initial.gap a η j|)

structure LinearData (a : Data) (η B r C : ℝ) : Prop where
  width : 0 < r
  src : 8*r ≤ a.σ
  pos : 0 < C
  low : ∀ e t, t ∈ region a η B e → ∀ j,
    ‖linearTrace a η t j - beamTrace a η t j‖ ≤ C*η^2*lowWeight a j
  high : ∀ e t, t ∈ region a η B e → ∀ j,
    ‖beamTrace a η t j‖ ≤ C*Real.sqrt η*W a t*shape a η r j
  diff : ∀ e t, t ∈ region a η B e → ∀ j,
    ‖beamTrace a η t j - (Real.sqrt η:ℂ)*carrierMode a η t j‖ ≤
      C*η*‖t‖*Real.sqrt η*W a t*shape a η r j

lemma linear_low (ha : a.Valid) (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ e t, t ∈ region a η B e → ∀ j,
      ‖linearTrace a η t j - beamTrace a η t j‖ ≤ C*η^2*lowWeight a j := by
  obtain ⟨K,hK,h⟩ := mode_estimate ha (length a B)
  have hu := ha.μ_pos
  have hl := Λ_pos ha
  have he := embed_pos ha.σ_pos
  refine ⟨(K+a.μ/‖a.Λ‖)*embed a.σ,by positivity,?_⟩
  filter_upwards [eta_small,h] with η hη hv e t ht j
  have h1 := hv _ (norm_length ha hB hη.2.2.1 ht) j
  have hh := hη.1
  have hz := norm_sub_le (linearTrace a η t j-beamTrace a η t j+
      (η:ℂ)^2*(fhat a j/a.Λ:ℂ)) ((η:ℂ)^2*(fhat a j/a.Λ:ℂ))
  rw [add_sub_cancel_right,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hh.le,
    norm_div,Complex.norm_real,Real.norm_of_nonneg (ha.fhat_pos _).le] at hz
  have h2 := (pow_le_pow_of_le_one hh.le hη.2.1 (by decide : 2 ≤ 3))
  calc
    _ ≤ K*η^2*decay a.σ j+η^2*(a.μ*decay a.σ j/‖a.Λ‖) := by
      apply hz.trans
      refine add_le_add (h1.trans ?_) ?_
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK.le) (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (fhat_le ha j) hl.le) (sq_nonneg _)
    _ = (K+a.μ/‖a.Λ‖)*η^2*decay a.σ j := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (decay_low ha j) (by positivity :
      0 ≤ (K+a.μ/‖a.Λ‖)*η^2)).trans_eq (by ring)

lemma linear_data (ha : a.Valid) (hB : 0 < B) {p : ℝ} (hp : 0 < p) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ p ∧ 0 < C ∧
      ∀ᶠ η in 𝓝[>] (0:ℝ), LinearData a η B r C := by
  obtain ⟨u,K,hu,hK,h⟩ := beam_estimate ha (length_pos ha hB)
  obtain ⟨V,hV,hv⟩ := linear_low ha hB
  let r := min p (min u a.σ / 8)
  let C := max V (K*Real.exp u)
  have h1 := ha.σ_pos
  have hr : 0 < r := by unfold r; positivity
  have hr' : 8*r ≤ min u a.σ := by unfold r; linarith [min_le_right p (min u a.σ / 8)]
  have hc : 0 < C := lt_max_of_lt_left hV
  have he : K*Real.exp u ≤ C := le_max_right ..
  refine ⟨r,C,hr,min_le_left ..,hc,?_⟩
  filter_upwards [eta_small,h,hv] with η hs hv' hl
  have hw (t : ℂ) (j : ℤ) :
      K * size a t * Real.exp (-u * Initial.gap a η j ^ 2) ≤ C*W a t*shape a η r j := by
    have ht := W_pos a t
    have hd : 0 < shape a η r j := Real.exp_pos _
    have hz := size_pos a t
    calc
      _ ≤ K*W a t*(Real.exp u*shape a η r j) := mul_le_mul
        (mul_le_mul_of_nonneg_left (size_W ha t) hK.le)
        (peak_width hu (hr'.trans (min_le_left ..)) j) (Real.exp_pos _).le (by positivity)
      _ = K*Real.exp u * W a t * shape a η r j := by ring
      _ ≤ _ := by gcongr
  refine ⟨hr,hr'.trans (min_le_right ..),hc,fun e t ht j =>
    (hl e t ht j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)) (low_pos ..).le),?_,?_⟩
  · intro e t ht j
    apply (hv' t (norm_length ha hB hs.2.2.1 ht) j).1.trans
    linarith only [mul_le_mul_of_nonneg_left (hw t j) (Real.sqrt_nonneg η)]
  intro e t ht j
  apply (hv' t (norm_length ha hB hs.2.2.1 ht) j).2.trans
  have := hs.1
  linarith only [mul_le_mul_of_nonneg_left (hw t j) (by positivity :
    0 ≤ η*‖t‖*Real.sqrt η)]

end Late
end DelayedHopf
