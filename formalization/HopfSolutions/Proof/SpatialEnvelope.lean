module

public import HopfSolutions.Proof.SpatialPeak

/-! A two-sided comparison to the shifted spatial distribution before inversion. -/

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

def Envelope (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (F : Waves) (h C K : ℝ) :=
  a.p*cdf a η (h-cut C η)-K*η ≤ mass a b η χ u .mixed F h ∧
  mass a b η χ u .mixed F h ≤ a.p*cdf a η (h+cut C η)+K*η

lemma Regions.lower (hr : Regions a b η χ u J h₁ C K ε M)
    (ha : a.Valid) (he : η ∈ Ioc 0 1) (hh : h ≤ h₁) (hk : 0 < K)
    (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F)
    (hi : Integrable (corrected a b η χ u .mixed F h) dx)
    (hm : MeasurableSet (omitted η (J η χ u))) (hd : 2*π*dx.real (omitted η (J η χ u)) ≤ B*η) :
    a.p*cdf a η (h-cut C η) - (K+a.p*B/(2*π))*η ≤ mass a b η χ u .mixed F h := by
  have hp := ha.plateau_pos he.1
  have hg (X) := sub_nonneg.mp (correction he.1 hp hb hf b u .mixed h X).1
  have hv := integral_lower hi (Clock.closed_sublevel ha η (h-cut C η)).measurableSet
    hm ha.p_pos.le (mul_nonneg hk.le (sq_nonneg η))
    (fun X => (Logistic.mem hp b χ u .mixed h X).1.trans (hg X))
  refine le_trans ?_ (hv ?_)
  · change a.p*cdf a η (h-cut C η)-_ ≤ a.p*cdf a η (h-cut C η)-_
    apply sub_le_sub_left
    rw [add_mul,div_mul_eq_mul_div]
    refine add_le_add (mul_le_mul_of_nonneg_left (pow_le_of_le_one he.1.le he.2 (by decide)) hk.le) ?_
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hd ha.p_pos.le]
  intro X hx hn
  have ht := (hr.inside _ hh X hx hn).2.1
  linarith only [hg X,(abs_le.mp ht).2,ha.plateau_gt he.1]

lemma Regions.upper (hr : Regions a b η χ u J h₁ C K ε M)
    (ha : a.Valid) (he : η ∈ Ioc 0 1)
    (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F)
    (hi : Integrable (corrected a b η χ u .mixed F h) dx)
    (hH : 0 < H) (hw : ∀ X ∈ (sublevel a η b.g₀), (stamp a η χ) h ≤ (fromVertex a b η χ X) 0 → (profile a b η χ u Extraction.mixed) h X ≤ H*η^(16/3:ℝ)) :
    mass a b η χ u .mixed F h ≤ a.p*cdf a η (h+cut C η)+(a.B+H+2*a.M)*η := by
  have hp := ha.plateau_pos he.1
  have hg (X) := (correction he.1 hp hb hf b u .mixed h X).2
  apply integral_upper hi (Clock.closed_sublevel ha η (h+cut C η)).measurableSet
  · intro X
    have h₀ := (Logistic.mem hp b χ u .mixed h X).2
    rw [plateau] at h₀
    linarith only [hg X,h₀,mul_pos hH he.1]
  intro X hx
  have hz : (profile a b η χ u Extraction.mixed) h X ≤ H*η^(16/3:ℝ) := by
    by_cases hx' : X ∈ (sublevel a η b.g₀)
    · exact hw X hx' (hr.before _ _ hx hx')
    rw [Logistic.outside hx']
    exact mul_nonneg hH.le (Real.rpow_pos_of_pos he.1 _).le
  have hh := Real.rpow_le_rpow_of_exponent_ge he.1 he.2 (by norm_num : (1:ℝ) ≤ 16/3)
  rw [Real.rpow_one] at hh
  linarith only [hz,mul_le_mul_of_nonneg_left hh hH.le,hg X,mul_pos ha.B_pos he.1]


def Distribution (a : Data) (b : Setup) (χ₀ h₁ : ℝ) :=
  ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ Uniform a χ₀ fun η χ u =>
    ∀ F, CarrierPair a η χ F → ∀ h ∈ Icc 0 h₁, Envelope a b η χ u F h C K

lemma distribution (ha : a.Valid) (hp : Prepared a b χ₀) (ho : OrderWith a b χ₀ d J)
    (hh : Partition a b χ₀ h₁ J) (hw : PeakWindow a b χ₀)
    (hr : Uniform a χ₀ (Readable a b)) : Distribution a b χ₀ h₁ := by
  obtain ⟨C,K,hC,hK,h₀⟩ := hh
  obtain ⟨_,_,h₀⟩ := h₀ 1 zero_lt_one
  obtain ⟨H,hH,h₁'⟩ := hw.1
  obtain ⟨_,_,B,_,_,_,hB,h₂⟩ := ho
  let K₁ := K+a.p*B/(2*π)
  let K₂ := a.B+H+2*a.M
  have hpos := ha.p_pos
  refine ⟨C,max K₁ K₂,hC,lt_max_of_lt_left (by unfold K₁; positivity),?_⟩
  filter_upwards [h₀,h₁',h₂,hr,hp.2 b.ball le_rfl,eta_small]
    with η h₃ h₄ h₅ h₆ h₇ he χ hc u hu F hf h ht
  have hb := (h₇ _ hc _ hu).2.1
  obtain ⟨_,_,_,_,hm,hd,_⟩ := h₅ _ hc _ hu
  have hi := (h₆ _ hc _ hu).integrable (ha.plateau_pos he.1) he.1 hb hf .mixed h
  have hh := h₃ _ hc _ hu
  have hη : η ∈ Ioc (0:ℝ) 1 := ⟨he.1,he.2.1⟩
  exact ⟨le_trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) he.1.le) _)
      (hh.lower ha hη ht.2 hK hb hf hi hm hd),
    le_trans (hh.upper ha hη hb hf hi hH (h₄ _ hc _ hu h).2)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) he.1.le))⟩

end Spatial
end DelayedHopf
