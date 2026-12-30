module

public import HopfSolutions.Proof.Levels

/-! The generalized inverse is attained at the requested level and stays away from both ends uniformly. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Clock


variable {a : Data} {η h g ρ₀ ρ c l α : ℝ}

lemma lim_bounds {q : ℝ → ℝ} {u : ℝ} (hl : 0 < l) (hu : u < h)
    (he : ∀ᶠ η in 𝓝[>] (0:ℝ), q η ∈ Icc l u) :
    0 < liminf q (𝓝[>] 0) ∧ liminf q (𝓝[>] 0) ≤ limsup q (𝓝[>] 0) ∧
    limsup q (𝓝[>] 0) < h := by
  have hlo : ∀ᶠ η in 𝓝[>] (0:ℝ), l ≤ q η := he.mono fun _ e => e.1
  have hhi : ∀ᶠ η in 𝓝[>] (0:ℝ), q η ≤ u := he.mono fun _ e => e.2
  have hu' := isBoundedUnder_of_eventually_le hhi
  have hl' := isBoundedUnder_of_eventually_ge hlo
  exact ⟨hl.trans_le (le_liminf_of_le hu'.isCoboundedUnder_ge hlo),
    liminf_le_limsup hu' hl', (limsup_le_of_le hl'.isCoboundedUnder_le hhi).trans_lt hu⟩

lemma invert {u : ℝ} (hlu : l ≤ u)
    (hc : ∀ t ∈ Icc l u, ContinuousAt (cdf a η) t)
    (hstrict : ∀ t ∈ Icc l u, ∀ s ∈ Icc t u, t < s → cdf a η t < cdf a η s)
    (hbelow : cdf a η l < α) (habove : α ≤ cdf a η u) :
    quantile a η α ∈ Icc l u ∧ IsLeast {x | α ≤ cdf a η x} (quantile a η α) ∧
    cdf a η (quantile a η α) = α := by
  have hcon : ContinuousOn (cdf a η) (Icc l u) := fun t ht => (hc t ht).continuousWithinAt
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hlu hcon
    (show α ∈ Icc _ _ from ⟨hbelow.le,habove⟩)
  have hm : IsLeast {x | α ≤ cdf a η x} t := by
    refine ⟨he.ge,?_⟩
    intro x hx
    change α ≤ cdf a η x at hx
    have hlx : l < x := lt_of_not_ge fun hg =>
      hbelow.not_ge (hx.trans (cdf_mono a η hg))
    by_contra! hu
    exact (hstrict x ⟨hlx.le,hu.le.trans ht.2⟩ t ⟨hu.le,ht.2⟩ hu).not_ge (he.trans_le hx)
  rw [quantile,hm.csInf_eq]
  exact ⟨ht,hm,he⟩

lemma quantileBounds (ha : a.Valid) (hl : Lattice a g) (hh : 0 < h)
    (hg : h / 2 ≤ 2*g) (hb : DistributionBounds a h ρ₀) (hρ : ρ ∈ Ioc 0 ρ₀) :
    QuantileBounds a h ρ := by
  have hp := ha.p_pos
  let w := ρ^2 / a.p
  have hw : 0 < w := div_pos (pow_pos hρ.1 _) hp
  obtain ⟨δ,hδ,hd⟩ := cdf_uniform ha hl hw
  obtain ⟨c,hc,he⟩ := hb
  let l := min δ (h/2)
  have h₀ : 0 < l := lt_min hδ (half_pos hh)
  have hu : l ≤ h/2 := min_le_right _ _
  have hh' := half_lt_self hh
  have hz : ∀ᶠ η in 𝓝[>] (0:ℝ), delay a ρ η ∈ Icc l (h/2) ∧
      IsLeast {z | w ≤ cdf a η z} (delay a ρ η) ∧ cdf a η (delay a ρ η) = w := by
    filter_upwards [hd,he,continuous_cdf ha hl,cdf_zero hl] with η hD hE hC hZ
    have hx := hD 0 ⟨le_rfl,by linarith⟩ l
      (by rw [sub_zero,abs_of_pos h₀]; exact min_le_left _ _)
    rw [hZ,sub_zero] at hx
    have hy : w ≤ cdf a η (h/2) := by
      apply (div_le_iff₀ hp).mpr
      linarith [hE.1,pow_le_pow_left₀ hρ.1.le hρ.2 2]
    apply invert hu (fun _ ht => hC _ ⟨h₀.le.trans ht.1,ht.2.trans hg⟩) _
      ((le_abs_self _).trans_lt hx) hy
    intro t ht s hs hts
    have hx' := hE.2.2 t ⟨h₀.le.trans ht.1,ht.2.trans hh'.le⟩ s ⟨hs.1,hs.2.trans hh'.le⟩
    exact sub_pos.mp ((mul_pos hc (sub_pos.mpr hts)).trans_le hx')
  exact ⟨⟨l,h/2,h₀,hh',hz⟩,lim_bounds h₀ hh' (hz.mono fun _ h' => h'.1)⟩

end Clock
end DelayedHopf
