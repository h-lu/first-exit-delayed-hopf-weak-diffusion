module

public import HopfSolutions.Proof.PatchBounds

/-! Uniform seed error against the complete pair, separating the source from the oscillatory part. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open DiskFlow Cells
variable {a : Data} {η χ h r C b D B e : ℝ} {U : Pair} {t : ℂ}
  {i : Side} {j : ℤ} {u : Trace}

def seedCost (r C D : ℝ) := 2*carrierCost r C + D*embed (2*r)

lemma seedCost_pos (hr : 0 < r) (hc : 0 < C) (hd : 0 < D) : 0 < seedCost r C D := by
  have := carrierCost_pos hr hc
  have := embed_pos (mul_pos zero_lt_two hr)
  unfold seedCost
  positivity

lemma scaled_low (he : 0 < η) (hd : LinearData a η B r D) (ht : t ∈ region a η B e) (j : ℤ) :
    ‖scaled a η (Initial.exactMode a η) t j - Initial.beamTrace a η t j / (Real.sqrt η:ℂ)‖ ≤
      D*s η*lowWeight a j := by
  rw [scaled,← sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_le_iff₀ (Real.sqrt_pos.mpr he)]
  apply (hd.low _ _ ht j).trans_eq
  rw [← s_eq he]
  ring

lemma scaled_diff (he : 0 < η) (hd : LinearData a η B r D) (ht : t ∈ region a η B e)
    (hn : 0 < N a η) (hb : b ∈ Icc 0 r) (j : ℤ) :
    ‖Initial.beamTrace a η t j / (Real.sqrt η:ℂ)-Initial.carrierMode a η t j‖ ≤
      D*embed (2*r)*η*‖t‖*W a t*E a η b j := by
  have hu := Real.sqrt_pos.mpr he
  have hw := W_pos a t
  have hp := hd.pos
  rw [div_sub' (Complex.ofReal_ne_zero.mpr hu.ne'),norm_div,Complex.norm_real,
    Real.norm_of_nonneg hu.le,div_le_iff₀ hu]
  apply (hd.diff _ _ ht j).trans
  have he' := shift_in_E hn hd.width hb (show 2*r ≤ 8*r by linarith [hd.width]) j
  exact (mul_le_mul_of_nonneg_left he' (by positivity :
    0 ≤ D*η*‖t‖*Real.sqrt η*W a t)).trans_eq (by ring)

lemma scaled_far (he : 0 < η) (hd : LinearData a η B r D) (ht : t ∈ region a η B e)
    (hn : 0 < N a η) (hb : b ∈ Icc 0 r) (hs : Real.exp (-r*(N a η:ℝ)) ≤ η)
    (hj : |index a η j| ≠ 1) :
    ‖Initial.beamTrace a η t j / (Real.sqrt η:ℂ)‖ ≤
      D*embed (2*r)*η*W a t*E a η b j := by
  have hu := Real.sqrt_pos.mpr he
  have hw := W_pos a t
  have hp := hd.pos
  have hg := embed_pos (mul_pos zero_lt_two hd.width)
  have hE := E_pos a η b j
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hu.le,div_le_iff₀ hu]
  apply (hd.high _ _ ht j).trans
  have he' := leak_peak hn hd.width hb (show 4*r ≤ 8*r by linarith [hd.width]) hj
  exact (mul_le_mul_of_nonneg_left (he'.trans (mul_le_mul_of_nonneg_right hs (by positivity)))
    (by positivity : 0 ≤ D*Real.sqrt η*W a t)).trans_eq (by ring)

lemma oscillatory_error (hc : CarrierData a η χ h r C U) (hd : LinearData a η B r D)
    (hs : strong a η r) (hx : e ≤ tStar a η-h) (ht : t ∈ region a η B e)
    (hb : b ∈ Icc 0 r) (j : ℤ) :
    ‖Initial.beamTrace a η t j / (Real.sqrt η:ℂ) + (patch a η U t j - pure a η U t j)‖ ≤
      seedCost r C D*(1+‖t‖)*η*W a t*E a η b j := by
  have he := hc.small.1
  have hw := W_pos a t
  have hp := hd.pos
  have hg := embed_pos (mul_pos zero_lt_two hd.width)
  have hE := E_pos a η b j
  have hk := carrierCost_pos hc.width hc.pos
  have hv := hc.foreign_wave (j := j) hs (ht.2.1.trans hx) hb
  have hm : 0 ≤ D*embed (2*r)*η*W a t*E a η b j := by positivity
  have hl : 0 ≤ carrierCost r C*η*W a t*E a η b j := by positivity
  have hl' := mul_nonneg hl (norm_nonneg t)
  unfold seedCost
  rcases eq_or_ne |index a η j| 1 with hj|hj
  · obtain ⟨i,hi⟩ := sign_exists hj
    rw [patch_leftover hc.site hi,← add_sub_assoc,← sub_eq_add_neg]
    apply (norm_sub_le ..).trans
    apply (add_le_add (scaled_diff he hd ht hc.site hb j)
      (hv i.other (hi ▸ side_ne i))).trans
    linarith only [hm,hl,hl',mul_nonneg hm (norm_nonneg t)]
  rw [patch_rest hj,zero_sub,← sub_eq_add_neg,pure_eq _ _ _ .plus]
  have h1 (i : Side) : index a η j ≠ i.sign := by
    intro h
    exact hj (by rw [h,sign_abs])
  apply (norm_sub_le ..).trans
  apply (add_le_add (scaled_far he hd ht hc.site hb (hs.one hc.small) hj)
    (norm_add_le_of_le (hv _ (h1 .plus)) (hv _ (h1 Side.plus.other)))).trans
  linarith only [hl',mul_nonneg hm (norm_nonneg t)]


lemma seed_error (hc : CarrierData a η χ h r C U) (hd : LinearData a η B r D)
    (hs : strong a η r) (hx : e ≤ tStar a η-h) (ht : t ∈ region a η B e)
    (hb : b ∈ Icc 0 r) (j : ℤ) :
    ‖scaled a η (seed a η U) t j - pure a η U t j‖ ≤
      D*s η*lowWeight a j+seedCost r C D*(1+‖t‖)*η*W a t*E a η b j := by
  rw [patch_add hc.small.1]
  have he := norm_add_le_of_le (scaled_low hc.small.1 hd ht j)
    (oscillatory_error hc hd hs hx ht hb j)
  rw [← add_assoc,sub_add_cancel,← add_sub_assoc] at he
  exact he

end Late
end DelayedHopf
