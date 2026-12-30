module

public import HopfSolutions.Proof.SpatialReplace
public import HopfSolutions.Proof.Distribution
public import HopfSolutions.Proof.Thin

/-! Separating the pre-vertex region and the relaxed interior on a common logarithmic strip. -/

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

def cut (C η : ℝ) := C*η*L η

lemma cut_zero (C : ℝ) : Tendsto (cut C) (𝓝[>] 0) (𝓝 0) := by
  unfold cut
  simpa only [cut,← mul_assoc,mul_zero] using tendsto_eta_L.const_mul C

lemma strip_small (hl : Lattice a g₀) (C : ℝ) (hd : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ h ∈ Icc 0 (2*g₀),
      dx.real (Clock.strip a η h (cut C η)) ≤ δ := by
  obtain ⟨v,hv,h⟩ := Clock.thin_uniform hl hd
  filter_upwards [h,(cut_zero C).eventually_le_const hv] with η h₀ hc t ht
  exact (measureReal_mono (show Clock.strip a η t (cut C η) ⊆ Clock.strip a η t v from
    fun _ hx => ⟨hx.1,hx.2.trans hc⟩)).trans (h₀ _ ht).le

def span (a : Data) (b : Setup) (B : ℝ) :=
  8/(3*a.p)+b.Kstar/a.p+(B+1/a.p)

lemma span_pos (ha : a.Valid) (hb : b.Valid a h₁) (hB : 0 < B) :
    0 < span a b B := by
  have hp := ha.p_pos
  have hk := zero_lt_one.trans hb.2.2.2.2.2.2.2.1
  unfold span
  positivity

lemma offset_range (ha : a.Valid) (hb : b.Valid a h₁) (_hB : 0 < B)
    (he : 0 < η) (hl : 1 ≤ L η) :
    0 < Logistic.offset a b η ∧
    Logistic.offset a b η + η*((B+1/a.p)*L η) ≤ cut (span a b B) η := by
  have hp := ha.p_pos
  have hk := zero_lt_one.trans hb.2.2.2.2.2.2.2.1
  have hl' := zero_lt_one.trans_le hl
  rw [Logistic.offset,cut,span]
  have ht := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (div_pos hk hp).le hl) he.le
  refine ⟨by positivity,?_⟩
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

lemma start_height (ha : a.Valid) (he : 0 < η) (b χ X) :
    fromVertex a b η χ X 0 = (stamp a η χ) ((gap a η) X - Logistic.offset a b η) := by
  rw [← Logistic.from_height he,Logistic.height_eq ha he,mul_zero,add_zero]
  rfl

lemma outer (ha : a.Valid) (hb : b.Valid a h₁) (hB : 0 < B)
    (he : 0 < η) (hl : 1 ≤ L η) (χ : ℝ)
    (hx : X ∉ sublevel a η (h+cut (span a b B) η)) :
    Past a b η χ X ((stamp a η χ) h) := by
  intro hx'
  have hg := ((Clock.sublevel_iff ..).mp hx').1
  have h₀ := lt_of_not_ge (fun h₀ => hx ((Clock.sublevel_iff ..).mpr ⟨hg,h₀⟩))
  have h₁' := (offset_range ha hb hB he hl).2
  have h₂ := ha.p_pos
  have h₃ := zero_lt_one.trans_le hl
  rw [start_height ha he]
  apply (stamp_order he a χ).monotone
  linarith only [h₀,h₁',show 0 < η*((B+1/a.p)*L η) by positivity]


lemma inner (ha : a.Valid) (hb : b.Valid a h₁) (hB : 0 < B)
    (he : 0 < η) (hl : 1 ≤ L η) (χ : ℝ)
    (hx : X ∈ sublevel a η (h-cut (span a b B) η)) (ht : t ≤ B*L η) :
    (1/a.p)*L η ≤ Transfer.elapsed a b η χ h X - t := by
  have hh := ((Clock.sublevel_iff ..).mp hx).2
  have hz := Logistic.height_eq ha he b χ X (Transfer.elapsed a b η χ h X)
  rw [Logistic.height_elapsed he] at hz
  have h₀ := offset_range ha hb hB he hl
  apply le_of_mul_le_mul_left _ he
  linarith only [hh,hz,h₀.1,h₀.2,mul_le_mul_of_nonneg_left ht he.le]

lemma post_start (he : 0 < η) (hx : ¬Past a b η χ X ((stamp a η χ) h)) :
    X ∈ (sublevel a η b.g₀) ∧ 0 < Transfer.elapsed a b η χ h X := by
  unfold Peak.Past at hx
  push Not at hx
  rw [fromVertex,mul_zero,add_zero] at hx
  exact ⟨hx.1,div_pos (sub_pos.mpr hx.2) (eps_pos he)⟩

lemma strip_of (hx : X ∈ sublevel a η (h+C)) (hy : X ∉ sublevel a η (h-C)) :
    X ∈ Clock.strip a η h C := by
  obtain ⟨hf,hg⟩ := (Clock.sublevel_iff ..).mp hx
  have hh : h-C < (gap a η) X := lt_of_not_ge (fun h₀ => hy ((Clock.sublevel_iff ..).mpr ⟨hf,h₀⟩))
  exact ⟨hf,abs_le.mpr ⟨by linarith,by linarith⟩⟩

end Spatial
end DelayedHopf
