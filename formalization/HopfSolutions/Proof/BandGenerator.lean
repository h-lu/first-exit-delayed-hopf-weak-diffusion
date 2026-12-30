module

public import HopfSolutions.Proof.ComparisonScale
public import HopfSolutions.Proof.PacketScale

/-! The exact carrier-time generator. The central and outer cells have a uniform detuning gap. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open Cells Band
variable {a : Data} {η : ℝ} {j : ℤ}

def generator (a : Data) (η : ℝ) (j : ℤ) (t : ℂ) :=
  (Initial.sectionTime a η t - zeta a η j)/(η:ℂ)

def normal (a : Data) (η : ℝ) := omega a η (N a η) ∈ Icc (-1/4) (1/4)

lemma normal_range (ha : a.Valid) : ∀ᶠ η in 𝓝[>] (0:ℝ), normal a η :=
  (Packet.omega_zero ha).eventually (Icc_mem_nhds (by norm_num) (by norm_num))

lemma off_lt (hn : 0 < N a η) (j : ℤ) : 2*depth a η j < (N a η:ℝ) := by
  unfold depth
  exact_mod_cast mem_offsets.mp (mem hn j)

lemma central (ha : a.Valid) (hn : 0 < N a η) (h : normal a η) (hj : index a η j = 0) :
    1/2 ≤ omega a η j := by
  have hh := off_lt hn j
  have he := decomp hn j
  rw [hj,zero_mul,zero_add] at he
  rw [depth,he] at hh
  have hu := pow_le_pow_left₀ (by positivity) hh.le 2
  rw [mul_pow,sq_abs] at hu
  have h₁ := h.1
  unfold omega at *
  linarith only [h₁,mul_le_mul_of_nonneg_left hu (mul_nonneg ha.D_pos.le
    (by unfold eps; positivity : 0 ≤ eps η))]

lemma frequency (hn : 0 < N a η) (j : ℤ) :
    |(index a η j:ℝ)| *(N a η:ℝ) - depth a η j ≤ |(j:ℝ)| ∧
    |(j:ℝ)| ≤ |(index a η j:ℝ)| *(N a η:ℝ) + depth a η j := by
  have he : (index a η j:ℝ)*(N a η:ℝ)+(off a η j:ℝ) = (j:ℝ) := by exact_mod_cast decomp hn j
  have hu := abs_add_le ((index a η j:ℝ)*(N a η:ℝ)) (off a η j:ℝ)
  have hv := abs_add_le (j:ℝ) (-(off a η j:ℝ))
  rw [show (j:ℝ) + -(off a η j:ℝ) = _ from
    (eq_sub_of_add_eq he).symm] at hv
  have hp : 0 < (N a η:ℝ) := by exact_mod_cast hn
  rw [abs_mul,abs_of_pos hp,abs_neg] at hv
  rw [he,abs_mul,abs_of_pos hp] at hu
  exact ⟨sub_le_iff_le_add.mpr hv,hu⟩

lemma outer (ha : a.Valid) (hn : 0 < N a η) (h : normal a η)
    (hj : 2 ≤ |index a η j|) : omega a η j ≤ -1/2 := by
  have hh : (2:ℝ) ≤ |(index a η j:ℝ)| := by exact_mod_cast hj
  have hp : 0 < (N a η:ℝ) := by exact_mod_cast hn
  have ht : 3*(N a η:ℝ) ≤ 2*|(j:ℝ)| := by
    linarith only [(frequency hn j).1,off_lt hn j,mul_le_mul_of_nonneg_right hh hp.le]
  have hu := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,mul_pow,sq_abs] at hu
  have h₁ := h.2
  unfold omega at *
  linarith only [h₁,mul_le_mul_of_nonneg_left hu (mul_nonneg ha.D_pos.le
    (by unfold eps; positivity : 0 ≤ eps η))]


lemma detune (_ha : a.Valid) (hn : 0 < N a η)
    (hu : Real.sqrt a.D*η^2*(N a η:ℝ) ≤ 2) (hk : k a η ≤ 1)
    (hj : |index a η j| = 1) :
    |w a ⟨η,0,|j|⟩| ≤ 4*Real.sqrt a.D*(1+depth a η j) := by
  obtain ⟨i,hi⟩ := sign_exists hj
  have hh := (frequency hn j).2
  rw [show |(index a η j:ℝ)| = 1 by exact_mod_cast hj,one_mul] at hh
  have hv : v a ⟨η,0,|j|⟩ ≤ 3 := by
    change Real.sqrt a.D*η^2*((|j|:ℤ):ℝ) ≤ 3
    rw [Int.cast_abs]
    have he : 2*|(j:ℝ)| ≤ 3*(N a η:ℝ) := by linarith [off_lt hn j]
    linarith only [hu,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ Real.sqrt a.D*η^2)]
  have hp : 0 ≤ v a ⟨η,0,|j|⟩ := by simp [v]; positivity
  have hx : |v a ⟨η,0,|j|⟩ + k a η| ≤ 4 := by
    rw [abs_of_nonneg (add_nonneg hp (show 0 ≤ k a η from Real.sqrt_nonneg _))]
    linarith
  have hy : |y a ⟨η,0,|j|⟩| ≤ Real.sqrt a.D*(1+depth a η j) := by
    rw [y,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    simp only [Int.cast_abs]
    rw [← gap_eq hn hi,Initial.gap]
    linarith only [abs_sub_le |(j:ℝ)| (N a η:ℝ) (k₀ a η),odd_distance (k₀ a η),
      show |(N a η:ℝ) - k₀ a η| ≤ 1 from odd_distance _]
  rw [w,abs_mul,abs_neg,mul_assoc]
  exact mul_le_mul hx hy (abs_nonneg _) (by norm_num)

lemma carrier_slope (ha : a.Valid) :
    ∃ C > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ j : ℤ, |index a η j| = 1 →
      ∀ t : ℂ, η*‖t‖ ≤ 1 →
      ‖generator a η j t-a.lam‖ ≤ C*η*(1+depth a η j) := by
  obtain ⟨K,hK,hs⟩ := Initial.shift_small ha
  have hp := ha.p_pos
  let C := (a.p+1)*(4*Real.sqrt a.D) + K
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [eta_small,hs,k_small ha,Contour.size_N ha] with η he hf hk hn j hj t ht
  let x : Site := ⟨η,0,|j|⟩
  have hw := detune ha hn.2.2 hn.2.1 hk.2.1 hj
  have hd := depth_nonneg a η j
  have hz : ‖Z a x‖ ≤ C*(1+depth a η j) := by
    have hu : |tilt a x| ≤ a.p*|w a x|+K := by
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_of_pos hp]
      exact add_le_add le_rfl (hf _)
    apply (norm_sub_le ..).trans
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    unfold C
    change |w a x| ≤ _ at hw
    linarith only [hu,hw,mul_le_mul_of_nonneg_left hw hp.le,mul_nonneg hK.le hd]
  have hu := slope ha (x := x) he.1 hk.2.2.1
  have hj' : zeta a η |j| = zeta a η j := by simp [zeta,omega]
  simp only [x,slow,mul_zero,add_zero,hj'] at hu
  have hh : (η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.1.ne'
  rw [show generator a η j t - a.lam = (η:ℂ)*(Z a x+η*t) by
    rw [generator,Initial.sectionTime,add_sub_right_comm,hu]
    unfold x
    field_simp
    ring]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg he.1.le]
  apply (mul_le_mul_of_nonneg_left (norm_add_le ..) he.1.le).trans
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg he.1.le]
  linarith only [mul_le_mul_of_nonneg_left hz he.1.le,mul_le_mul_of_nonneg_left ht he.1.le,
    mul_nonneg he.1.le hd]

end Late
end DelayedHopf
