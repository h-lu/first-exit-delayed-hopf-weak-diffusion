module

public import HopfSolutions.Proof.InvertRate

/-! The two time errors, retaining the absence of the length term off the exceptional set. -/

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

def tol (c k s : ℝ) := c*s/(2*(1+1/k))

lemma tol_pos (hc : 0 < c) (hk : 0 < k) (hs : 0 < s) : 0 < tol c k s := by
  unfold tol
  positivity

lemma absorb (he : 0 < η) (hc : 0 < c) (hk : 0 < k) (hs : 0 < s)
    (hg : k*η ≤ D) (hε : ε ≤ tol c k s) : ε*(D+η) ≤ c*D*s/2 := by
  have hn := (mul_pos hk he).trans_le hg
  have ht : D+η ≤ (1+1/k)*D := by
    rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    exact add_le_add le_rfl ((le_div_iff₀' hk).mpr hg)
  refine (mul_le_mul_of_nonneg_right hε (by positivity)).trans
    ((mul_le_mul_of_nonneg_left ht (tol_pos hc hk hs).le).trans_eq ?_)
  unfold tol
  field_simp

lemma Steep.bound (q : Steep f g l r η c k) (hx : x ∈ Icc l r) (hy : y ∈ Icc l r)
    (hd : 0 < δ) (hk : 0 < K) (ht : ε ≤ tol c k (min 1 δ))
    (hh : |f x-f y| ≤ ε*(g x+η)+loss a K η) :
    |x-y| ≤ (1+2*K/c)*η ∧ (a.p ∉ exceptional → |x-y| ≤ δ*η) := by
  have he := q.domain
  have hc := q.rate
  have hs := lt_min zero_lt_one hd
  have h₀ := absorb he hc q.height hs (q.floor x hx) ht
  have h₁' := q.locate hx hy ⟨hs,min_le_left ..⟩ (hh.trans (add_le_add h₀ le_rfl))
  have hz : 0 < 2*K/c := by positivity
  rcases h₁' with h | h
  · exact ⟨h.trans (mul_le_mul_of_nonneg_right ((min_le_left ..).trans
      (le_add_of_nonneg_right hz.le)) he.le),fun _ =>
        h.trans (mul_le_mul_of_nonneg_right (min_le_right ..) he.le)⟩
  have h₂ := h.trans (mul_le_mul_of_nonneg_left (loss_range hk he a).2 zero_le_two)
  constructor
  · rw [add_mul,div_mul_eq_mul_div]
    exact le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀' hc).mpr (by linarith only [h₂]))
  intro hn
  rw [loss,ite_eq_right hn,mul_zero] at h
  exact (nonpos_of_mul_nonpos_right h hc).trans (mul_pos hd he).le

lemma stamp_dist (he : 0 < η) (hh : |x-y| ≤ K*η) (a χ) :
    |(stamp a η χ) x - (stamp a η χ) y| ≤ K*eps η := by
  rw [stamp,stamp,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos (pow_pos he 3)]
  exact (mul_le_mul_of_nonneg_left hh (pow_pos he 3).le).trans_eq (by rw [eps]; ring)

end Invert
end DelayedHopf
