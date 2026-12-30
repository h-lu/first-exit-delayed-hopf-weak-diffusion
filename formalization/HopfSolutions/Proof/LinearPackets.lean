module

public import HopfSolutions.Proof.BeamWeight
public import HopfSolutions.Proof.StripSums

/-! Two separated pointwise envelopes for the full linear continuation on a bounded entrance section. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Initial


open Band
variable {a : Data} {η r K : ℝ} {z : ℂ}

def low (a : Data) (j : ℤ) : ℂ := fhat a j / a.Λ
def high (a : Data) (η r : ℝ) (j : ℤ) := Real.exp (-(8*r)*|gap a η j|)

structure Packets (a : Data) (η r K : ℝ) (z : ℂ) : Prop where
  src : ∀ j, ‖low a j‖ ≤ K*decay (8*r) j
  small : ∀ j, ‖linearTrace a η z j - beamTrace a η z j + (η:ℂ)^2*low a j‖ ≤
      K*η^3*decay (8*r) j
  peak : ∀ j, ‖beamTrace a η z j‖ ≤ K*Real.sqrt η*high a η r j
  diff : ∀ j, ‖beamTrace a η z j - (Real.sqrt η:ℂ)*carrierMode a η z j‖ ≤
      K*η*Real.sqrt η*high a η r j

lemma size_bound (a : Data) {B : ℝ} (hz : ‖z‖ ≤ B) :
    size a z ≤ Real.exp (‖a.lam‖*B) := by
  rw [size,Real.exp_le_exp]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  gcongr

lemma peak_width {u : ℝ} (hu : 0 < u) (hr : 8*r ≤ u) (j : ℤ) :
    Real.exp (-u*gap a η j^2) ≤ Real.exp u * high a η r j := by
  rw [high,← Real.exp_add,Real.exp_le_exp]
  have hh : |gap a η j| ≤ 1 + gap a η j ^ 2 := by
    nlinarith [sq_nonneg (|gap a η j|-1),sq_abs (gap a η j)]
  nlinarith only [mul_le_mul_of_nonneg_left hh hu.le,mul_le_mul_of_nonneg_right hr
    (abs_nonneg (gap a η j))]

lemma packet_estimate (ha : a.Valid) {B : ℝ} (hB : 0 < B) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ z : ℂ, ‖z‖ ≤ B → Packets a η r K z := by
  obtain ⟨u,V,hu,hV,hv⟩ := beam_estimate ha hB
  obtain ⟨U,hU,h⟩ := mode_estimate ha B
  let r := min a.σ u / 8
  have hs := ha.σ_pos
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : 8*r ≤ a.σ := by unfold r; linarith [min_le_left a.σ u]
  have hr₂ : 8*r ≤ u := by unfold r; linarith [min_le_right a.σ u]
  let G := Real.exp (‖a.lam‖*B)
  let P := V * G * Real.exp u
  let K := max (max (a.μ/‖a.Λ‖) U) (max P (P*B))
  have hP : 0 < P := by unfold P G; positivity
  have hK : 0 < K := lt_max_of_lt_right (lt_max_of_lt_left hP)
  have hK₁ : a.μ/‖a.Λ‖ ≤ K := (le_max_left ..).trans (le_max_left ..)
  have hK₂ : U ≤ K := (le_max_right ..).trans (le_max_left ..)
  have hK₃ : P ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hK₄ : P*B ≤ K := (le_max_right ..).trans (le_max_right ..)
  have hc (j : ℤ) : Real.exp (-a.σ*|(j:ℝ)|) ≤ decay (8*r) j := by
    unfold decay
    gcongr
  refine ⟨r,K,hr,hK,?_⟩
  filter_upwards [eta_small,h,hv] with η he hf hg z hz
  have hη := he.1
  have ht := hz.trans (le_mul_of_one_le_right hB.le he.2.2.1)
  have hw : V * size a z * Real.exp u ≤ P := by
    unfold P
    have := size_pos a z
    gcongr
    exact size_bound a hz
  have hh (j : ℤ) : 0 < high a η r j := Real.exp_pos _
  constructor
  · intro j
    rw [low,norm_div,Complex.norm_real,Real.norm_of_nonneg (ha.fhat_pos _).le]
    refine (div_le_div_of_nonneg_right (fhat_le ha j) (norm_nonneg _)).trans ?_
    rw [mul_div_right_comm]
    have := ha.μ_pos
    exact mul_le_mul hK₁ (hc j) (Real.exp_pos _).le hK.le
  · intro j
    refine (hf z ht j).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right hK₂ (by positivity)) (hc j)
      (Real.exp_pos _).le (by positivity)
  · intro j
    refine (hg z ht j).1.trans ((mul_le_mul_of_nonneg_left (peak_width hu hr₂ j)
      (by have := size_pos a z; positivity)).trans ?_)
    rw [show V * Real.sqrt η * size a z * (Real.exp u * high a η r j) =
      V*size a z * Real.exp u * Real.sqrt η * high a η r j by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hw.trans hK₃) (Real.sqrt_nonneg _)) (hh _).le
  · intro j
    refine (hg z ht j).2.trans ((mul_le_mul_of_nonneg_left (peak_width hu hr₂ j)
      (by have := size_pos a z; positivity)).trans ?_)
    rw [show V * η * ‖z‖ * Real.sqrt η * size a z * (Real.exp u * high a η r j) =
      V*size a z * Real.exp u * ‖z‖ * η * Real.sqrt η * high a η r j by ring]
    have ht' := (mul_le_mul hw hz (norm_nonneg _) hP.le).trans hK₄
    have := hh j
    gcongr

lemma Packets.coarse (h : Packets a η r K z) (hK : 0 < K) (he : η ∈ Ioc 0 1) (j : ℤ) :
    ‖linearTrace a η z j - beamTrace a η z j‖ ≤ 2*K*η^2*decay (8*r) j := by
  have hu := norm_sub_le (linearTrace a η z j - beamTrace a η z j + (η:ℂ)^2*low a j)
    ((η:ℂ)^2*low a j)
  rw [add_sub_cancel_right,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg he.1.le] at hu
  refine hu.trans ((add_le_add (h.small j) (mul_le_mul_of_nonneg_left (h.src j)
    (sq_nonneg _))).trans ?_)
  have hv : η^3 ≤ η^2 := pow_le_pow_of_le_one he.1.le he.2 (by decide)
  nlinarith only [mul_le_mul_of_nonneg_right hv
    (mul_nonneg hK.le (decay_pos (8*r) j).le)]

end Initial
end DelayedHopf
