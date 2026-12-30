module

public import HopfSolutions.Proof.SpatialUsable

/-! The interior plateau and uniform error estimates on the transition strip. -/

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

structure Regions (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (J : Covers)
    (h₁ C K ε M : ℝ) : Prop where
  before : ∀ h X, X ∉ (sublevel a η (h+cut C η)) → (Peak.Past a b η χ X) ((stamp a η χ) h)
  inside : ∀ h ≤ h₁, ∀ X ∈ (sublevel a η (h-cut C η)), X ∉ (omitted η (J η χ u)) →
    ¬(Peak.Past a b η χ X) ((stamp a η χ) h) ∧ |(plateau a η)-(profile a b η χ u Extraction.mixed) h X| ≤ K*η^2 ∧
      |‖u ((stamp a η χ) h) X‖^2-(profile a b η χ u Extraction.mixed) h X| ≤ ε*((sensitivity a b η χ u) h X+η)
  after : ∀ h ≤ h₁, ∀ X, ¬(Peak.Past a b η χ X) ((stamp a η χ) h) → X ∉ (omitted η (J η χ u)) →
    |‖u ((stamp a η χ) h) X‖^2-(profile a b η χ u Extraction.mixed) h X| ≤ ε*(sensitivity a b η χ u) h X+M*η

lemma Timed.deep (ht : Timed a b η χ u X v h₁ B ε M) (ha : a.Valid) (hb : b.Valid a h₁)
    (hB : 0 < B) (hv : 0 < v) (he : 0 < η) (hl : 1 ≤ L η) (hp : (plateau a η) ≤ 2)
    (hh : h ≤ h₁) (hx : X ∈ sublevel a η (h-cut (span a b B) η)) :
    ¬(Peak.Past a b η χ X) ((stamp a η χ) h) ∧ |(plateau a η)-(profile a b η χ u Extraction.mixed) h X| ≤ (4*(v⁻¹)^2)*η^2 ∧
      |‖u ((stamp a η χ) h) X‖^2-(profile a b η χ u Extraction.mixed) h X| ≤ ε*((sensitivity a b η χ u) h X+η) := by
  have hl' := zero_lt_one.trans_le hl
  have h₀ := ha.p_pos
  have h₁' := inner ha hb hB he hl χ hx ht.timing.bound
  have h₂ := sub_pos.mp ((show 0 < 1/a.p*L η by positivity).trans_le h₁')
  have h₃ := span_pos ha hb hB
  have h₄ : 0 < cut (span a b B) η := by unfold cut; positivity
  have hx' := Clock.sublevel_mono a η
    (show h-cut (span a b B) η ≤ b.g₀ by linarith [hb.2.1,hb.2.2.1]) hx
  refine ⟨fun hq => ?_,?_,ht.late h hh h₂.le⟩
  · have hg := hq hx'
    rw [fromVertex,mul_zero,add_zero] at hg
    exact (ht.timing.pos.trans h₂).not_ge (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hg) (eps_pos he).le)
  have hh' := Logistic.beyond ha he hx' ht.timing (Transfer.elapsed a b η χ h X)
  rw [Logistic.height_elapsed he] at hh'
  rw [hh']
  exact Logistic.gap_late ha he hp hv h₁'

lemma Timed.post (ht : Timed a b η χ u X v h₁ B ε M) (he : 0 < η)
    (hh : h ≤ h₁) (hx : ¬(Peak.Past a b η χ X) ((stamp a η χ) h)) :
    |‖u ((stamp a η χ) h) X‖^2-(profile a b η χ u Extraction.mixed) h X| ≤ ε*(sensitivity a b η χ u) h X+max M ε*η := by
  rcases le_total (Transfer.elapsed a b η χ h X) (thresholdTime a b η χ u X v) with hy | hy
  · exact (ht.early _ (post_start he hx).2.le hy).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left ..) he.le))
  exact (ht.late _ hh hy).trans (by
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right ..) he.le))


def Partition (a : Data) (b : Setup) (χ₀ h₁ : ℝ) (J : Covers) :=
  ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ ε > (0:ℝ), ∃ M > (0:ℝ),
    Uniform a χ₀ fun η χ u => Regions a b η χ u J h₁ C K ε M

theorem partition (ha : a.Valid) (hb : b.Valid a h₁) (hd : 0 < d) (hv : 0 < v)
    (hs : TwoScales a b χ₀ d J V) (hp : PointComparison a b χ₀ h₁ v J V) :
    Partition a b χ₀ h₁ J := by
  obtain ⟨B,hB,hg⟩ := timed hb hd hv hs hp
  refine ⟨span a b B,4*(v⁻¹)^2,span_pos ha hb hB,by positivity,fun ε hε => ?_⟩
  obtain ⟨M,hM,hh⟩ := hg ε hε
  refine ⟨max M ε,lt_max_of_lt_left hM,?_⟩
  filter_upwards [eta_small,hh,(Logistic.plateau_tendsto a).eventually_le_const
    (ha.p_lt_one.trans_le one_le_two)] with η he ht h₀ χ hc u hu
  have hw := ht _ hc _ hu
  have hl := he.2.2.1
  refine ⟨fun _ _ hx => outer ha hb hB he.1 hl χ hx,fun h hy X hx hn => ?_,
    fun _ hy _ hx hn => (hw _ (post_start he.1 hx).1 hn).post he.1 hy hx⟩
  have hη := he.1
  have hl' := zero_lt_one.trans_le hl
  have h₃ := span_pos ha hb hB
  have h₄ : 0 < cut (span a b B) η := by unfold cut; positivity
  have hx' := Clock.sublevel_mono a η
    (show h-cut (span a b B) η ≤ b.g₀ by linarith [hb.2.1,hb.2.2.1]) hx
  exact (hw _ hx' hn).deep ha hb hB hv he.1 hl h₀ hy hx

end Spatial
end DelayedHopf
