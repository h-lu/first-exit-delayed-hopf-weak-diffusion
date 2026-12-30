module

public import HopfSolutions.Proof.InvertBrackets

/-! Comparing the first RMS hit to the unique corrected-mass root on the same trajectory. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Invert

open Peak Spatial
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {d : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : ℝ → ℝ} {S : Set ℝ}

def Matched (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (F : Waves) (e : Extraction)
    (h₁ ρ K r δ : ℝ) :=
  ∃ H s, MassRoot a b η χ u e F h₁ ρ H ∧ H ∈ Ioo r (h₁/2) ∧ First a .rms u ρ s ∧
    |s-(stamp a η χ) H| ≤ K*eps η ∧ (a.p ∉ exceptional → |s-(stamp a η χ) H| ≤ δ*eps η)

def Matching (a : Data) (b : Setup) (χ₀ h₁ ρ₀ : ℝ) (e : Extraction) :=
  ∀ ρ ∈ Ioc 0 ρ₀, ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ δ > (0:ℝ), Uniform a χ₀ fun η χ u =>
    ∀ F, CarrierPair a η χ F → Matched a b η χ u F e h₁ ρ K r δ

lemma matched (ha : a.Valid) (he : η ∈ Ioc 0 1) (hp : (plateau a η) ≤ 2) (hK : 0 < K)
    (hε : 0 < ε) (hk : K*η ≤ ε) (hl : r ∈ Ioo 0 (h₁/2)) (hρ : ρ ∈ Ioc 0 ρ₀)
    (hr : ε ≤ ρ^2/16) (hd : ε ≤ c/6)
    (hq : ∀ s ∈ Icc (-a.T) ((stamp a η χ) r), energy u s < ρ^2/2)
    (hy : ρ₀^2+c ≤ a.p*cdf a η (h₁/2))
    (hc : ∀ h ∈ Icc 0 h₁, Control a b η χ u F e K ε h)
    (h₀ : 0 < sc a η χ) (hu : ContinuousOn u a.window)
    (hs : Steep (mass a b η χ u e F) (average a b η χ u) r h₁ η B k)
    (hδ : 0 < δ) (ht : ε ≤ tol B k (min 1 δ)) :
    Matched a b η χ u F e h₁ ρ (1+2*K/B) r δ := by
  obtain ⟨hl',hm',he'⟩ := tests ha he hp hK hε hk hl hρ hr hd hq hy hc h₀
  obtain ⟨H,hH,hH'⟩ := root hl hc hs.strict hl' hm'
  have h₂ := hl.1.trans hl.2
  have h₃ : h₁/2 ≤ h₁ := by linarith
  have hx' : 0 ≤ (stamp a η χ) r := add_nonneg h₀.le (mul_nonneg (pow_pos he.1 3).le hl.1.le)
  obtain ⟨x,hx,hf,hv⟩ := first ha he.1 hu hρ.1 ⟨hl.1,hl.2.le⟩ hx'
    (hc _ ⟨h₂.le,h₃⟩).mem (fun s hy' => (hq s hy').trans (half_lt_self (sq_pos_of_pos hρ.1))) he'
  have hh := (hc x ⟨hl.1.le.trans hx.1.le,hx.2.le⟩).err
  rw [hv,← hH.2.2.1,abs_sub_comm] at hh
  obtain ⟨h₄,h₅⟩ := hs.bound (show x ∈ Icc r h₁ from ⟨hx.1.le,hx.2.le⟩)
    ⟨hH'.1.le,hH.2.1.2⟩ hδ hK ht hh
  exact ⟨H,_,hH,hH',hf,stamp_dist he.1 h₄ a χ,fun hn => stamp_dist he.1 (h₅ hn) a χ⟩


theorem matching (ha : a.Valid) (hb : b.Valid a h₁) (hh : 0 < h₁) (hl : ClockExists a)
    (hd : DistributionBounds a h₁ ρ₀) (hq : Quiet a χ₀)
    (hc : Core a b χ₀ h₁ e) (hg : Lower a b χ₀ h₁) :
    Matching a b χ₀ h₁ ρ₀ e := by
  obtain ⟨K,hK,h₀⟩ := hc
  obtain ⟨c,hc,h₁'⟩ := hd
  intro ρ hρ
  have hr := sq_pos_of_pos hρ.1
  obtain ⟨s,hs,h₂⟩ := hq _ (half_pos hr)
  let r := min s (h₁/4)
  have hr' : r ∈ Ioo 0 (h₁/2) := ⟨lt_min hs (by positivity),
    lt_of_le_of_lt (min_le_right ..) (by linarith)⟩
  obtain ⟨k,hk,h₃⟩ := hg r ⟨hr'.1,hr'.2.trans (half_lt_self hh)⟩
  have hv := speed_pos ha hk
  refine ⟨1+2*K/speed a k,r,by positivity,hr'.1,fun δ hδ => ?_⟩
  let ε := min (min (ρ^2/16) (c/6)) (tol (speed a k) k (min 1 δ))
  have hε : 0 < ε := lt_min (lt_min (by positivity) (by positivity))
    (tol_pos hv hk (lt_min zero_lt_one hδ))
  have h₄ := ha.p_pos
  filter_upwards [eta_small,h₀ ε hε,h₁',h₂,h₃,placement ha hb hl χ₀,
    scale K hε,scale K (show 0 < a.p/4*k by positivity),
    (Logistic.plateau_tendsto a).eventually_le_const (ha.p_lt_one.trans_le one_le_two)]
    with η he h₅ h₆ h₇ h₈ hw h₉ h₁₀ hp χ hχ u hu F hf
  have hctrl := h₅ _ hχ _ hu _ hf
  have hst := steep ha he.1 hr'.1 hk h₁₀.le (h₈ _ hχ _ hu) hctrl
  exact matched ha ⟨he.1,he.2.1⟩ hp hK hε h₉.le hr' hρ
    ((min_le_left ..).trans (min_le_left ..)) ((min_le_left ..).trans (min_le_right ..))
    (fun t ht => h₇ _ hχ _ hu t ⟨ht.1,ht.2.trans
      ((stamp_order he.1 a χ).monotone (min_le_left ..))⟩)
    h₆.1 hctrl (stamp_pos he.1 hb (hw _ hχ)) hu.1 hst hδ (min_le_right ..)

end Invert
end DelayedHopf
