module

public import HopfSolutions.Proof.SpatialMiddle

/-! A short arc with a positive lower bound for the unsaturated profile. -/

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

def BoundedArc (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (h k K : ℝ) :=
  ∃ x : ℝ, ∀ y ∈ Ioc x (x+η/2), (y:Space) ∈ (sublevel a η b.g₀) ∧ (Logistic.raw a b η χ u Extraction.mixed) h y ∈ Icc k K

lemma arc (ha : a.Valid) (hl : Lattice a b.g₀) (ho : OrderWith a b χ₀ d J)
    (hp : Partition a b χ₀ h₁ J) (hw : PeakWindow a b χ₀)
    (hs : TwoScales a b χ₀ d J V) (hr : Reach a b h₁) (hr' : r ∈ Ioo 0 h₁) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ Uniform a χ₀ fun η χ u =>
      ∀ h ∈ Icc r h₁, BoundedArc a b η χ u h k K := by
  obtain ⟨c,K,hc,hK,hs⟩ := hs.2
  obtain ⟨M,hM,hb⟩ := between ha hl ho hp hw hr hr'
  obtain ⟨B,_,hB⟩ := steps hl zero_lt_one
  have hP := ha.p_pos
  refine ⟨√(a.p/2)/(c⁻¹*Real.exp (a.p*B)),K*Real.exp (a.p*B)*M,
    by positivity,by positivity,?_⟩
  filter_upwards [eta_small,hb,hs,hB,scale B (half_pos hl.1)] with
    η he h₀ h₂ h₃ h₄ χ hχ u hu h hh
  obtain ⟨x,hx,hn,hx'⟩ := h₀ _ hχ _ hu _ hh
  have hx₀ := Clock.sublevel_mono _ _ (half_le_self hl.1.le) hx
  refine ⟨x,fun y hy => ?_⟩
  have ht : |y-x| ≤ η/2 := by rw [abs_of_pos (sub_pos.mpr hy.1)]; linarith [hy.2]
  obtain ⟨hy',hd⟩ := h₃.near hl.1 h₄.le hx (ht.trans (by linarith [he.1]))
  obtain ⟨_,_,h₅,h₆⟩ := h₂ _ hχ _ hu x hx₀ hn y ht
    (Clock.sublevel_mono _ _ (by linarith [hl.1] : b.g₀ ≤ 3*b.g₀/2) hy')
  have h₇ := (le_inv_mul_iff₀ hc).mpr h₅
  have h₈ := raw_ratio ha he.1 (abs_le.mp hd).2 (inv_pos.mpr hc).le h₇ h
  rw [abs_sub_comm] at hd
  have h₉ := raw_ratio ha he.1 (abs_le.mp hd).2 hK.le h₆ h
  exact ⟨hy',(div_le_iff₀' (by positivity)).mpr (hx'.1.trans h₈),
    h₉.trans (mul_le_mul_of_nonneg_left hx'.2 (by positivity))⟩

def floorValue (a : Data) (k K : ℝ) := a.p^2*k^2/(2+K^2)^2

lemma floor_pos (ha : a.Valid) (hk : 0 < k) (K) : 0 < floorValue a k K := by
  have hp := ha.p_pos
  unfold floorValue
  positivity

lemma weight_floor (ha : a.Valid) (he : 0 < η) (hp : (plateau a η) ≤ 2)
    (hk : 0 < k) (hx : X ∈ (sublevel a η b.g₀)) (hy : (Logistic.raw a b η χ u Extraction.mixed) h X ∈ Icc k K) :
    floorValue a k K ≤ (sensitivity a b η χ u) h X := by
  have h₀ := ha.plateau_pos he
  have h₂ := ha.plateau_gt he
  rw [Logistic.sensitivity_eq,Logistic.profile_eq h₀ hx,Logistic.weight_curve h₀,floorValue]
  exact div_le_div₀ (by positivity) (mul_le_mul (pow_le_pow_left₀ ha.p_pos.le h₂.le _)
    (pow_le_pow_left₀ hk.le hy.1 _) (sq_nonneg _) (sq_nonneg _)) (by positivity)
    (pow_le_pow_left₀ (by positivity)
      (add_le_add hp (pow_le_pow_left₀ (hk.le.trans hy.1) hy.2 2)) 2)

end Spatial
end DelayedHopf
