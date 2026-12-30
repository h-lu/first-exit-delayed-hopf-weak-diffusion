module

public import HopfSolutions.Proof.SpatialInterference

/-! Pointwise control of the two translated cross terms. -/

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

lemma cross_cont (hf : CarrierPair a η χ F) (h) : Continuous (cross a η χ F h) :=
  continuous_const.mul (Complex.continuous_re.comp
    (((fourier _ : Profile).continuous).mul (((hf .plus).1 _).mul
      (continuous_star.comp ((hf .minus).1 _)))))

lemma cross_le (ha : a.Valid) (hb : BoundedPair a η χ)
    (hf : CarrierPair a η χ F) (h X) :
    |(cross a η χ F h) X| ≤ 4*a.M := by
  have hx := pow_le_pow_left₀ (norm_nonneg _) (sum_size hb hf (time a η χ h) X) 2
  have hn := sq_nonneg ‖(Peak.sum a η F (time a η χ h)) X‖
  rw [sum_power,mul_pow,Real.sq_sqrt ha.M_pos.le] at hx
  rw [sum_power] at hn
  have hw := wave_range hb hf h X
  exact abs_le.mpr ⟨by linarith only [hn,hw.2,ha.M_pos],by linarith only [hx,hw.1]⟩

lemma product_dist (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F)
    (hz : Band.Spatial (fun i => F i t) K) (X : Space) (y : ℝ) :
    ‖product F t (X+(y:Space))-product F t X‖ ≤ 2*√a.M*K*|y| := by
  let Y := X+(y:Space)
  have he : product F t Y-product F t X =
      F .plus t Y*conj (F .minus t Y-F .minus t X)+
        (F .plus t Y-F .plus t X)*conj (F .minus t X) := by
    rw [product,product,map_sub]
    ring
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,RCLike.norm_conj,RCLike.norm_conj]
  have hh := hz .minus X y
  exact (add_le_add (mul_le_mul (wave_size hb hf _ _ _) hh (norm_nonneg _) (Real.sqrt_nonneg _))
    (mul_le_mul (hz .plus X y) (wave_size hb hf _ _ _) (norm_nonneg _)
      ((norm_nonneg _).trans hh))).trans_eq (by ring)

lemma cross_shift (hb : BoundedPair a η χ) (hf : CarrierPair a η χ F)
    (hz : Band.Spatial (fun i => F i (time a η χ h)) K) (hn : 0 < N a η) (X : Space) :
    |(cross a η χ F h) X+(cross a η χ F h) (X+((turn a η):Space))| ≤ 4*√a.M*K*|(turn a η)| := by
  rw [cross,cross,flip hn,neg_mul,Complex.neg_re,mul_neg,← sub_eq_add_neg,
    ← mul_sub,← Complex.sub_re,← mul_sub,abs_mul,abs_of_pos zero_lt_two]
  apply (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) zero_le_two).trans
  rw [norm_mul,beat,norm_wave,one_mul,norm_sub_rev]
  exact (mul_le_mul_of_nonneg_left (product_dist hb hf hz X (turn a η)) zero_le_two).trans_eq (by ring)

end Spatial
end DelayedHopf
