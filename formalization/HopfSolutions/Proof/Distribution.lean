module

public import HopfSolutions.Proof.LevelArc

/-! The lower slope in the distribution law and the admissible range of small RMS levels. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Clock


variable {a : Data} {η h k g r K b : ℝ}

lemma arc_gain (ha : a.Valid) (hg : 0 < g) (hr : 0 < r) (hK : 0 < K)
    (hm : IsLeast (times a η) (tStar a η)) (hl : Local a η g r K)
    (hh : 0 ≤ h) (hhk : h < k) (hk : k ≤ g) (h1 : k < 1) (ht : cdf a η k < 1)
    (hb : 0 < b) (hbr : b ≤ r) (hbp : b ≤ 2*π) (hbs : 2*K/r * b ≤ 1/4) :
    b/(2*π) * (k-h) ≤ cdf a η k - cdf a η h := by
  obtain ⟨x,hx⟩ := level_point ha hm (by linarith : 0 ≤ (h+k)/2)
    (by linarith : (h+k)/2 ≤ k) ht
  have hx' : (x:Space) ∈ sublevel a η (3*g) := by
    change arrival a η x ≤ ↑(tStar a η + 3*g)
    rw [hx,WithTop.coe_le_coe]; linarith
  have hgap : gap a η x = (h+k)/2 := by
    rw [gap,tx,hx,WithTop.untopD_coe,add_sub_cancel_left]
  have hq : b * (k-h) < b := mul_lt_of_lt_one_right hb (by linarith)
  rw [cdf,cdf,← measureReal_sdiff (sublevel_mono a η hhk.le)
    (closed_sublevel ha _ _).measurableSet,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (2*π)]
  apply arc_lower ((closed_sublevel ha _ _).measurableSet.diff
    (closed_sublevel ha _ _).measurableSet) (x := x) (hq.le.trans hbp)
  intro y hy
  have hv : |y-x| ≤ b * (k-h) := by
    rw [abs_of_pos (sub_pos.mpr hy.1)]
    linarith [hy.2]
  obtain ⟨hy',hz⟩ := hl.gap_le hr hx' (hv.trans_lt (hq.trans_le hbr))
  rw [hgap] at hz
  have ht' := (abs_le.mp (hz.trans (mul_le_mul_of_nonneg_left hv (by positivity))))
  have h₂ := mul_le_mul_of_nonneg_right hbs (sub_nonneg.mpr hhk.le)
  refine ⟨(sublevel_iff _ _ _ _).mpr ⟨hy',by linarith⟩,fun he => ?_⟩
  have := ((sublevel_iff _ _ _ _).mp he).2
  linarith

lemma short_range (ha : a.Valid) (hl : Lattice a g) :
    ∃ H > (0:ℝ), H < g/4 ∧ H < 1 ∧
    ∀ᶠ η in 𝓝[>] (0:ℝ), cdf a η H < 1 := by
  obtain ⟨δ,hδ,hd⟩ := cdf_uniform ha hl zero_lt_one
  have hg := hl.1
  let H := min (min δ (g/8)) (1/2)
  have hH : 0 < H := by unfold H; positivity
  have hh : H ≤ g/8 := (min_le_left _ _).trans (min_le_right _ _)
  have hh' : H ≤ 1/2 := min_le_right _ _
  have hh'' : H ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨H,hH, by linarith, by linarith,?_⟩
  filter_upwards [hd,cdf_zero hl] with η hd' h0
  have hu := hd' 0 ⟨le_rfl,by positivity⟩ H (by rwa [sub_zero,abs_of_pos hH])
  rw [h0,sub_zero] at hu
  exact (le_abs_self _).trans_lt hu

lemma uniform_gain (ha : a.Valid) (hl : Lattice a g) :
    ∃ H c : ℝ, 0 < H ∧ H < g/4 ∧ 0 < c ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      ∀ h ∈ Icc 0 H, ∀ k ∈ Icc h H, c * (k-h) ≤ cdf a η k - cdf a η h := by
  obtain ⟨r,K,hr,hK,h⟩ := local_lattice hl
  obtain ⟨H,hH,hg,h1,hc⟩ := short_range ha hl
  obtain ⟨_,_,hm⟩ := hl.2.1
  let b := min r (min (2*π) (r/(8*K)))
  have hb : 0 < b := by unfold b; positivity
  have hbr : b ≤ r := min_le_left _ _
  have hbp : b ≤ 2*π := (min_le_right _ _).trans (min_le_left _ _)
  have hbs : 2*K/r * b ≤ 1/4 := by
    have hv : b ≤ r/(8*K) := (min_le_right _ _).trans (min_le_right _ _)
    apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*K/r)).trans
    field_simp
    norm_num
  refine ⟨H,b/(2*π),hH,hg,by positivity,?_⟩
  filter_upwards [h,hc,hm] with η hx hu hy z hz w hw
  rcases hw.1.eq_or_lt with he|he
  · simp [he]
  exact arc_gain ha hl.1 hr hK hy.2.1 hx hz.1 he
    (by linarith [hw.2]) (hw.2.trans_lt h1) ((cdf_mono a η hw.2).trans_lt hu) hb hbr hbp hbs

theorem distribution (ha : a.Valid) (hl : Lattice a g) :
    ∃ H > (0:ℝ), H < g/4 ∧ ∀ h₁ ∈ Ioc 0 H, ∃ R > (0:ℝ),
      R < Real.sqrt a.p ∧ ∀ ρ₀ ∈ Ioc 0 R, DistributionBounds a h₁ ρ₀ := by
  obtain ⟨H,c,hH,hg,hc,hh⟩ := uniform_gain ha hl
  refine ⟨H,hH,hg,?_⟩
  intro h₁ h₁'
  let d := a.p * (c * (h₁/2)) / 2
  have hp := ha.p_pos
  have ht := h₁'.1
  have hd : 0 < d := by unfold d; positivity
  let R := min (Real.sqrt d) (Real.sqrt a.p / 2)
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R,hR,(min_le_right _ _).trans_lt (half_lt_self (Real.sqrt_pos.mpr hp)),?_⟩
  intro ρ₀ hρ
  have hrs : ρ₀^2 ≤ d := (pow_le_pow_left₀ hρ.1.le
    (hρ.2.trans (min_le_left _ _)) 2).trans_eq (Real.sq_sqrt hd.le)
  refine ⟨min c d,lt_min hc hd,?_⟩
  filter_upwards [hh,atomless hl,cdf_zero hl] with η h₀ ha' hZ
  have hlo := h₀ 0 ⟨le_rfl,hH.le⟩ (h₁/2) ⟨(half_pos ht).le,(half_le_self ht.le).trans h₁'.2⟩
  rw [hZ,sub_zero,sub_zero] at hlo
  refine ⟨?_,fun h hu => ha' h ⟨hu.1,by linarith [hu.2,h₁'.2]⟩,?_⟩
  · have hm : min c d ≤ d := min_le_right _ _
    unfold d at hm hrs
    linarith [mul_le_mul_of_nonneg_left hlo hp.le]
  · intro h hu k hv
    exact (mul_le_mul_of_nonneg_right (min_le_left c d) (sub_nonneg.mpr hv.1)).trans
      (h₀ h ⟨hu.1,hu.2.trans h₁'.2⟩ k ⟨hv.1,hv.2.trans h₁'.2⟩)

end Clock
end DelayedHopf
