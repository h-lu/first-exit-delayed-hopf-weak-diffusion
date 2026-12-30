module

public import HopfSolutions.Proof.ClockExists

/-! Consequences of the moving-level estimate for all finite distribution functions, including the endpoint h=0. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Clock


variable {a : Data} {η h k g δ ε : ℝ}

def strip (a : Data) (η h δ : ℝ) : Set Space :=
  {X | arrival a η X ≠ ⊤ ∧ |gap a η X - h| ≤ δ}

def Thin (a : Data) (η g : ℝ) (d : ℕ) (K : ℝ) : Prop :=
  ∀ h ∈ Icc 0 (2*g), ∀ v ∈ Ioc 0 g,
    2*π * dx.real (strip a η h v) ≤ K * Real.rpow v (d:ℝ)⁻¹

lemma thin_lattice (h : Lattice a g) : ∃ (d : ℕ) (K : ℝ), 0 < d ∧ 0 < K ∧
    ∀ᶠ η in 𝓝[>] (0 : ℝ), Thin a η g d K := by
  obtain ⟨_,_,d,_,_,K,hd,_,_,hK,H⟩ := h
  exact ⟨d,K,hd,hK,H.mono fun _ hx => hx.2⟩

lemma small_width {d : ℕ} {K : ℝ} (hd : 0 < d) (hg : 0 < g) (he : 0 < ε) :
    ∃ δ ∈ Ioc 0 g, K * Real.rpow δ (d:ℝ)⁻¹ < 2*π * ε := by
  have hdp : 0 < (d:ℝ)⁻¹ := by positivity
  have hu : Tendsto (fun x : ℝ => K * Real.rpow x (d:ℝ)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hdp.ne'] using (eta_tendsto.rpow_const
      (Or.inr hdp.le)).const_mul K
  obtain ⟨δ,hδ,hg',h⟩ := (eta_small.and ((eta_tendsto.eventually (ge_mem_nhds hg)).and
    (hu.eventually (gt_mem_nhds (by positivity : 0 < 2*π*ε))))).exists
  exact ⟨δ,⟨hδ.1,hg'⟩,h⟩

lemma Thin.narrow {d : ℕ} {K : ℝ} (ht : Thin a η g d K) (hd : 0 < d)
    (hg : 0 < g) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ h ∈ Icc 0 (2*g), dx.real (strip a η h δ) < ε := by
  obtain ⟨δ,hδ,hh⟩ := small_width (K := K) hd hg he
  refine ⟨δ,hδ.1,fun h hx => ?_⟩
  exact lt_of_mul_lt_mul_left ((ht h hx δ hδ).trans_lt hh) (by positivity)

lemma thin_uniform (hl : Lattice a g) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ h ∈ Icc 0 (2*g),
      dx.real (strip a η h δ) < ε := by
  obtain ⟨d,K,hd,_,h⟩ := thin_lattice hl
  obtain ⟨δ,hδ,hh⟩ := small_width (K := K) hd hl.1 he
  refine ⟨δ,hδ.1,?_⟩
  filter_upwards [h] with η ht z hz
  exact lt_of_mul_lt_mul_left ((ht z hz δ hδ).trans_lt hh) (by positivity)

lemma diff_le_strip (ha : a.Valid) (hδ : |k-h| ≤ δ) :
    |cdf a η k - cdf a η h| ≤ dx.real (strip a η h δ) := by
  rcases le_total h k with hk|hk
  · rw [abs_of_nonneg (sub_nonneg.mpr (cdf_mono a η hk)), cdf,cdf,←
      measureReal_sdiff (sublevel_mono a η hk) (closed_sublevel ha _ _).measurableSet]
    refine measureReal_mono ?_
    rintro X ⟨hx,hx'⟩
    obtain ⟨hf,hg⟩ := (sublevel_iff _ _ _ _).mp hx
    have hh : h < gap a η X := lt_of_not_ge fun e =>
      hx' ((sublevel_iff _ _ _ _).mpr ⟨hf,e⟩)
    exact ⟨hf,by rw [abs_of_pos (sub_pos.mpr hh)]; linarith [(abs_le.mp hδ).2]⟩
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (cdf_mono a η hk)), cdf,cdf,←
      measureReal_sdiff (sublevel_mono a η hk) (closed_sublevel ha _ _).measurableSet]
    refine measureReal_mono ?_
    rintro X ⟨hx,hx'⟩
    obtain ⟨hf,hg⟩ := (sublevel_iff _ _ _ _).mp hx
    have hh : k < gap a η X := lt_of_not_ge fun e =>
      hx' ((sublevel_iff _ _ _ _).mpr ⟨hf,e⟩)
    exact ⟨hf,by rw [abs_of_nonpos (sub_nonpos.mpr hg)]; linarith [(abs_le.mp hδ).1]⟩

lemma cdf_uniform (ha : a.Valid) (hl : Lattice a g) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ h ∈ Icc 0 (2*g), ∀ k,
      |k-h| ≤ δ → |cdf a η k - cdf a η h| < ε := by
  obtain ⟨δ,hδ,h⟩ := thin_uniform hl he
  refine ⟨δ,hδ,h.mono ?_⟩
  exact fun _ hx _ hh _ hk => (diff_le_strip ha hk).trans_lt (hx _ hh)

lemma atomless (hl : Lattice a g) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ h ∈ Icc 0 (2*g), dx {X | arrival a η X =
      ↑(tStar a η + h)} = 0 := by
  obtain ⟨d,K,hd,_,h⟩ := thin_lattice hl
  filter_upwards [h] with η hx z hz
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm _ measureReal_nonneg
  by_contra! he
  obtain ⟨δ,hδ,hh⟩ := hx.narrow hd hl.1 he
  apply (hh z hz).not_ge
  refine measureReal_mono ?_
  intro X hX
  change arrival a η X = ↑(tStar a η + z) at hX
  refine ⟨by simp [hX],?_⟩
  rw [gap,tx,hX,WithTop.untopD_coe,add_sub_cancel_left,sub_self,abs_zero]
  exact hδ.le

lemma continuous_cdf (ha : a.Valid) (hl : Lattice a g) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ h ∈ Icc 0 (2*g), ContinuousAt (cdf a η) h := by
  obtain ⟨d,K,hd,_,h⟩ := thin_lattice hl
  filter_upwards [h] with η hx z hz
  apply Metric.continuousAt_iff.mpr
  intro ε he
  obtain ⟨δ,hδ,hh⟩ := hx.narrow hd hl.1 he
  refine ⟨δ,hδ,?_⟩
  intro k hk
  rw [Real.dist_eq] at hk ⊢
  exact (diff_le_strip ha hk.le).trans_lt (hh z hz)

lemma cdf_zero (hl : Lattice a g) : ∀ᶠ η in 𝓝[>] (0 : ℝ), cdf a η 0 = 0 := by
  obtain ⟨_,_,hh⟩ := hl.2.1
  filter_upwards [atomless hl,hh] with η hx hm
  have hz := hx 0 ⟨le_rfl,by linarith [hl.1]⟩
  apply measureReal_mono_null _ ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hz)
  intro X hX
  obtain ⟨hf,hg⟩ := (sublevel_iff a η 0 X).mp hX
  have he := le_antisymm hg (gap_nonneg hm.2.1 hf)
  unfold gap tx at he
  cases h : arrival a η X with
  | top => exact (hf h).elim
  | coe y =>
    simp only [h,WithTop.untopD_coe,sub_eq_zero] at he
    simp [h,he]

end Clock
end DelayedHopf
