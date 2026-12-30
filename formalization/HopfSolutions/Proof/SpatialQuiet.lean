module
public import HopfStatements.Exits
public import HopfSolutions.Proof.SpatialIndicator

/-! Uniformly small energy over the full earlier slow-time interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spatial

open Peak
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {j n : ℤ} {d m : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : Space → ℝ} {S : Set Space}

def Quiet (a : Data) (χ₀ : ℝ) :=
  ∀ δ > (0:ℝ), ∃ r > (0:ℝ), Uniform a χ₀ fun η χ u =>
    ∀ s ∈ Icc (-a.T) (stamp a η χ r), energy u s < δ

lemma low (ha : a.Valid) (hl : Lattice a g₀) (hd : 0 < δ) :
    ∃ r > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ h ≤ r, cdf a η h < δ := by
  obtain ⟨r,hr,hh⟩ := Clock.cdf_uniform ha hl hd
  refine ⟨r,hr,?_⟩
  filter_upwards [hh,Clock.cdf_zero hl] with η h₀ h₁ t ht
  have hg := h₀ 0 ⟨le_rfl,mul_nonneg zero_le_two hl.1.le⟩ r
    (by rw [sub_zero,abs_of_pos hr])
  rw [h₁,sub_zero] at hg
  exact (Clock.cdf_mono a η ht).trans_lt ((le_abs_self _).trans_lt hg)

theorem quiet (ha : a.Valid) (hb : b.Valid a h₁) (hl : Lattice a b.g₀)
    (hn : NonlinearFlow a χ₀) (hh : History a b χ₀) :
    Quiet a χ₀ := by
  obtain ⟨M,hM,hm⟩ := hn
  obtain ⟨K,hK,hk⟩ := hh
  intro δ hd
  obtain ⟨r,hr,hr'⟩ := low ha hl (show 0 < δ/2/M^2 by positivity)
  let l := min (r/2) (b.g₀/4)
  have hg := hl.1
  have h₀ : 0 < l := by unfold l; positivity
  have he' : Tendsto (fun η => K^2*η) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using eta_tendsto.const_mul (K^2)
  refine ⟨l,h₀,?_⟩
  filter_upwards [eta_small,hm,hk,hr',placement ha hb hl.2.1 χ₀,
    (cut_zero (span a b 1)).eventually_le_const (half_pos hr),
    he'.eventually_le_const (half_pos hd)] with η he hn' hh' hr'' hw h₃ h₄ χ hc u hu s hs
  have hw' := hw _ hc
  have ht := hs.2.trans (((stamp_order he.1 a χ).monotone
    (show l ≤ b.g₀/4 from min_le_right ..)).trans hw'.stop)
  have hz := (hn' _ hc).2 _ hu s ⟨hs.1,ht.trans hw'.cap⟩
  have h₂ := hr'' (l+cut (span a b 1) η) (by linarith [show l ≤ r/2 from min_le_left ..])
  have h₅ := (lt_div_iff₀' (sq_pos_of_pos hM)).mp h₂
  refine lt_of_le_of_lt (integral_upper (energy_int u s)
    (Clock.closed_sublevel ha η (l+cut (span a b 1) η)).measurableSet (p := M^2)
      (ε := K^2*η) ?_ ?_) ?_
  · intro X
    exact (pow_le_pow_left₀ (norm_nonneg _) (((u s).norm_coe_le_norm X).trans hz) _).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) he.1.le))
  · intro X hx
    have hp := outer ha hb zero_lt_one he.1 he.2.2.1 χ hx
    have hq := hh' _ hc _ hu s ⟨hs.1,ht⟩ X (fun hx' => hs.2.trans (hp hx'))
    simpa only [mul_pow,Real.sq_sqrt he.1.le] using pow_le_pow_left₀ (norm_nonneg _) hq 2
  change M^2*cdf a η (l+cut (span a b 1) η)+K^2*η < δ
  linarith only [h₅,h₄]

end Spatial
end DelayedHopf
