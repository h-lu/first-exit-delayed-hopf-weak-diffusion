module

public import HopfSolutions.Proof.PicardDefect

/-! Uniform nonvanishing on the analytic disk, before evolution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Picard

open Metric Persist
variable {a : Data} {η χ s t r R x y v δ A B C D H K M P : ℝ}
variable {X : Space} {f g : ℂ → ℂ} {u : Trajectory} {z w : ℂ} {n m : ℕ}

variable {d : Frame} {l : Filter Frame} {F G U W V : Family}

def Away (l : Filter Frame) (r : ℝ) (F : Family) :=
  ∀ᶠ d in l, ∀ t ∈ (life d.η), ∀ z ∈ patch d r, F d t z ≠ 0

lemma Away.narrow (hf : Away l r F) (hr : R ≤ r) : Away l R F :=
  hf.mono fun _ h _ ht _ hz => h _ ht _ (patch_mono hr hz)

lemma Regular.reciprocal (hf : Regular l r F) (hn : Away l r F) : Regular l r (F⁻¹) := by
  filter_upwards [hf,hn] with d hd hn
  exact ⟨fun _ ht _ hz => (hd.space _ ht _ hz).inv (hn _ ht _ hz),
    fun _ hz => (hd.time _ hz).inv₀ (fun _ ht => hn _ ht _ hz)⟩

lemma initial_lower (q : Regime a l) :
    ∃ v > (0:ℝ), ∀ᶠ d in l, ∀ t ∈ (life d.η), ∀ z ∈ patch d 1, v ≤ ‖initial d t z‖ := by
  obtain ⟨B,hB,h⟩ := (initial_size q).reflected
  have hp := half_pos q.valid.p_pos
  refine ⟨a.p/2/B,div_pos hp hB,?_⟩
  filter_upwards [h,q.plateau,(defect_size q).small q.vanishes (by decide) hp]
    with d hd hh hf t ht z hz
  have h₀ := hd _ ht _ hz
  rw [scale_zero,mul_one] at h₀
  have he := norm_le_norm_sub_add (base a d t z) (initial d t z*rev initial d t z)
  rw [norm_mul,show base a d t z = ((plateau a d.η):ℂ) from rfl,Complex.norm_real,
    Real.norm_of_nonneg hh.2.1.le] at he
  have h₁ : ‖((plateau a d.η):ℂ)-initial d t z*rev initial d t z‖ ≤ a.p/2 := hf _ ht _ hz
  rw [div_le_iff₀ hB]
  linarith only [hh.1,he,h₁,mul_le_mul_of_nonneg_left h₀ (norm_nonneg (initial d t z))]

lemma initial_away (q : Regime a l) : Away l 1 initial := by
  obtain ⟨v,hv,h⟩ := initial_lower q
  exact h.mono fun _ hd _ ht _ hz => norm_pos_iff.mp (hv.trans_le (hd _ ht _ hz))

lemma inverse_size (q : Regime a l) : Size l 1 0 initial⁻¹ := by
  obtain ⟨v,hv,h⟩ := initial_lower q
  refine ⟨v⁻¹,inv_pos.mpr hv,?_⟩
  filter_upwards [h] with d hd t ht z hz
  simp only [Pi.inv_apply,norm_inv,scale_zero,mul_one]
  simpa only [one_div] using one_div_le_one_div_of_le hv (hd _ ht _ hz)

end Picard
end DelayedHopf
