module

public import HopfSolutions.Proof.InvertSlope

/-! Local sensitivity detects a fixed shift on either side of the true hitting height. -/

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

namespace Steep

variable (q : Steep f g l r η c k)
include q

lemma detect (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hs : s ∈ Ioc 0 1)
    (hd : s*η ≤ |x-y|) : c*g x*s ≤ |f x - f y| := by
  have he := q.domain
  have h₀ := mul_pos hs.1 he
  have h₁' := mul_le_of_le_one_left he.le hs.2
  have hm : c*g x/η*(s*η) = c*g x*s := by field_simp
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hd
    have hu : x+s*η ∈ Icc l r := ⟨by linarith [hx.1],by linarith [hy.2]⟩
    obtain ⟨t,ht,hg⟩ := q.increment hx hu (by linarith)
    have ht' : t ∈ Icc l r := Icc_subset_Icc hx.1 hu.2 (Ioo_subset_Icc_self ht)
    have hh := q.nearby _ hx _ ht' (by rw [abs_of_neg (sub_neg.mpr ht.1)]; linarith [ht.2])
    have hv := mul_le_mul_of_nonneg_right hh h₀.le
    rw [hm] at hv
    rw [add_sub_cancel_left] at hg
    exact hv.trans (hg.le.trans ((sub_le_sub_right
      (q.strict.monotoneOn hu hy (by linarith)) _).trans (by rw [abs_sub_comm]; exact le_abs_self _)))
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hd
  have hu : x-s*η ∈ Icc l r := ⟨by linarith [hy.1],by linarith [hx.2]⟩
  obtain ⟨t,ht,hg⟩ := q.increment hu hx (by linarith)
  have ht' : t ∈ Icc l r := Icc_subset_Icc hu.1 hx.2 (Ioo_subset_Icc_self ht)
  have hh := q.nearby _ hx _ ht' (by rw [abs_of_pos (sub_pos.mpr ht.2)]; linarith [ht.1])
  have hv := mul_le_mul_of_nonneg_right hh h₀.le
  rw [hm] at hv
  rw [sub_sub_cancel] at hg
  exact hv.trans (hg.le.trans ((sub_le_sub_left (q.strict.monotoneOn hy hu (by linarith)) _).trans
    (le_abs_self _)))

lemma locate (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hs : s ∈ Ioc 0 1)
    (hh : |f x-f y| ≤ c*g x*s/2 + D) :
    |x-y| ≤ s*η ∨ c*|x-y| ≤ 2*D := by
  rcases le_total |x-y| (s*η) with h|h
  · exact Or.inl h
  exact Or.inr ((q.dist hx hy).trans (by linarith only [hh,q.detect hx hy hs h]))

end Steep

end Invert
end DelayedHopf
