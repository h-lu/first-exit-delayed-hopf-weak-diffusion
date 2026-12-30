module

public import HopfSolutions.Proof.InvertWeight

/-! A mean-value bound with a uniform part and a local sensitivity part. -/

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

structure Steep (f g : ℝ → ℝ) (l r η c k : ℝ) : Prop where
  domain : 0 < η
  rate : 0 < c
  height : 0 < k
  floor : ∀ x ∈ Icc l r, k*η ≤ g x
  diff : ∀ x ∈ Icc l r, DifferentiableAt ℝ f x
  uniform : ∀ x ∈ Icc l r, c ≤ deriv f x
  nearby : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, |x-y| ≤ η → c*g x/η ≤ deriv f y

namespace Steep

variable (q : Steep f g l r η c k)
include q

lemma positive (hx : x ∈ Icc l r) : 0 < g x :=
  (mul_pos q.height q.domain).trans_le (q.floor _ hx)

lemma increment (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hh : x < y) :
    ∃ t ∈ Ioo x y, deriv f t * (y-x) = f y-f x := by
  have ht : Icc x y ⊆ Icc l r := Icc_subset_Icc hx.1 hy.2
  obtain ⟨t,ht',hd⟩ := exists_deriv_eq_slope f hh
    (fun z hz => (q.diff z (ht hz)).continuousAt.continuousWithinAt)
    (fun z hz => (q.diff _ (ht (Ioo_subset_Icc_self hz))).differentiableWithinAt)
  exact ⟨t,ht',(eq_div_iff (sub_pos.mpr hh).ne').mp hd⟩

lemma gain (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hh : x < y) :
    c*(y-x) ≤ f y-f x := by
  obtain ⟨t,ht,he⟩ := q.increment hx hy hh
  have ht' := Icc_subset_Icc hx.1 hy.2 (Ioo_subset_Icc_self ht)
  exact (mul_le_mul_of_nonneg_right (q.uniform _ ht') (sub_pos.mpr hh).le).trans_eq he

lemma strict : StrictMonoOn f (Icc l r) := by
  intro x hx y hy hxy
  exact sub_pos.mp ((mul_pos q.rate (sub_pos.mpr hxy)).trans_le (q.gain hx hy hxy))

lemma dist (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    c*|x-y| ≤ |f x-f y| := by
  rcases lt_trichotomy x y with h|rfl|h
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h),abs_sub_comm]
    exact (q.gain hx hy h).trans (le_abs_self _)
  · simp
  rw [abs_of_pos (sub_pos.mpr h)]
  exact (q.gain hy hx h).trans (le_abs_self _)

end Steep

end Invert
end DelayedHopf
