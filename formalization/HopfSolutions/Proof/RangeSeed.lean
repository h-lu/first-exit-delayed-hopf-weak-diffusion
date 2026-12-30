module

public import HopfSolutions.Proof.RangeCarriers

/-! Harmonic leakage and early data with no phase restriction on the carrier data. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late.Wide

open DiskFlow Cells
variable {a : Data} {η χ h r C b B e H L : ℝ} {U : Pair} {t : ℂ}
  {i : Side} {j : ℤ}

namespace CarrierData
variable (u : CarrierData a η χ h r C U)
include u

lemma foreign_wave (hs : strong a η r) (ht : t.re ≤ tStar a η-h)
    (hb : b ∈ Icc 0 r) (i : Side) (hj : index a η j ≠ i.sign) :
    ‖mode U i t (j-shift a η i)‖ ≤ carrierCost r C*η*W a t*E a η b j := by
  have hc := u.pos
  have hw := W_pos a t
  apply (u.bound _ ht i _).1.trans
  have hv := shifted_tail u.site u.width hb
    (show 4*r ≤ 8*r by linarith [u.width]) i hj
  have h1 := embed_pos (mul_pos zero_lt_two u.width)
  have h2 := E_pos a η b j
  exact (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right
    (hs.one u.small) (by positivity))) (by positivity : 0 ≤ C*W a t)).trans_eq (by unfold carrierCost; ring)

lemma leak_tri {n : ℤ} (hs : strong a η r) (ht : t.re ≤ tStar a η-h)
    (hb : b ∈ Icc 0 r) (hi : |index a η j| = 1) (hj : index a η j ≠ n)
    (i k l : Side) :
    ‖coeff (j-n*N a η) (tri U i k l t)‖ ≤
      carrierCost r C*η*(W a t)^3*E a η b j := by
  have hc := u.pos
  have hw := W_pos a t
  apply (u.cube _ ht i k l _).trans
  have hv := on_carrier u.site u.width hb
    (show 4*r ≤ 8*r by linarith [u.width]) hi hj
  have h1 := embed_pos (mul_pos zero_lt_two u.width)
  have h2 := E_pos a η b j
  exact (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right
    (hs.one u.small) (by positivity))) (by positivity : 0 ≤ C*(W a t)^3)).trans_eq
      (by unfold carrierCost; ring)

lemma leak (hs : strong a η r) (ht : t.re ≤ tStar a η-h)
    (hb : b ∈ Icc 0 r) (hi : index a η j = i.sign) :
    ‖Cells.react (pure a η U) t j - coeff (off a η j) (fundamental U i t)‖ ≤
      5*carrierCost r C*η*(W a t)^3*E a η b j := by
  have ht' : (conj t).re ≤ tStar a η-h := ht
  have h' : |index a η j| = 1 := hi ▸ sign_abs i
  have h1 : index a η j ≠ -i.sign := by rw [hi]; cases i <;> norm_num [Side.sign]
  have h2 : index a η j ≠ 3*i.sign := by rw [hi]; cases i <;> norm_num [Side.sign]
  have h3 : index a η j ≠ -(3*i.sign) := by rw [hi]; cases i <;> norm_num [Side.sign]
  have h₁ := u.leak_tri hs ht hb h' h1
  have h₂ := u.leak_tri hs ht hb h' h2 i i.other i
  have h₃ := u.leak_tri hs ht hb h' h3 i.other i.other.other i.other
  have h₄ := norm_add_le_of_le (norm_add_le_of_le (h₁ i.other i.other i.other)
    (h₁ i.other i.other.other i.other.other)) (h₁ i.other.other i.other.other i.other)
  rw [pure_cubic a η U i t (u.pure_sum ht) (u.pure_sum ht') j,side_shift u.site hi,
    add_assoc,add_assoc,add_sub_cancel_left]
  rw [fundamental,map_add,map_add,thirdTerm,thirdTerm,shift,
    ← neg_mul,← mul_assoc,← neg_mul]
  exact (norm_add_le_of_le h₄ (norm_add_le_of_le h₂ h₃)).trans_eq (by ring)
end CarrierData

lemma seed_regular (ha : a.Valid) (hb : Contour.Apex a (slow a η B))
    (hc : CarrierData a η χ h r C U) (hx : e ≤ tStar a η-h) :
    Iteration.Regular (slab a η B e) (seed a η U) := by
  have hs : IsCompact (slab a η B e) := Contour.compact ha hb _
  have h₀ : Approximable (slab a η B e) (time a η) :=
    Approximable.of_entire (by unfold time; fun_prop)
  have hh := hc.approx hs h₀ (fun _ hz => (time_le hc.small.1 hz).trans hx)
  intro j
  apply (Approximable.of_entire (Initial.entire a η j)).add
  apply Approximable.mul (Approximable.const _) _ hs
  unfold patch
  split_ifs
  · exact hh .plus _
  · exact hh .minus _
  exact Approximable.const _

lemma CarrierData.slope (hc : CarrierData a η χ h r C U)
    (ht : t.re ≤ tStar a η-h) (hb : b ∈ Icc 0 r) (j : ℤ) :
    (1+depth a η j)*‖patch a η U t j‖ ≤
      patchCost r C*W a t*Real.exp (2*a.M*t.re)*E a η b j := by
  have hr := hc.width
  have hp := hc.pos
  have hw := W_pos a t
  have he := E_pos a η b j
  rcases eq_or_ne |index a η j| 1 with hj|hj
  · obtain ⟨i,hi⟩ := sign_exists hj
    rw [patch_main hi]
    have h₁ := (hc.bound t ht i (off a η j)).2
    have hd := depth_nonneg a η j
    have h₂ : Real.exp (-(2*r)*depth a η j) ≤ embed (2*r) * E a η b j := by
      rw [← gap_eq hc.site hi]
      exact shift_in_E hc.site hr hb le_rfl j
    have h₃ := (spend hr hd).trans
      (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1+1/r))
    have h₄ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1+depth a η j)
    apply h₄.trans
    change (1+depth a η j)*(C*W a t*Real.exp (2*a.M*t.re)*
      Real.exp (-(8*r)*depth a η j)) ≤ _
    unfold patchCost
    linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity :
      0 ≤ C*W a t*Real.exp (2*a.M*t.re))]
  rw [patch_rest hj,norm_zero,mul_zero]
  have := patchCost_pos hr hp
  positivity

lemma CarrierData.patch_bound (hc : CarrierData a η χ h r C U)
    (ht : t.re ≤ tStar a η-h) (hb : b ∈ Icc 0 r) (j : ℤ) :
    ‖patch a η U t j‖ ≤ patchCost r C*W a t*Real.exp (2*a.M*t.re)*E a η b j :=
  (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (depth_nonneg ..))).trans
    (hc.slope ht hb j)

open Contour Iteration

lemma early_seed (ha : a.Valid) (hb : Opening a η (slow a η B))
    (hs : |slow a η B-a.p-a.B*η| ≤ H*η^2)
    (hc : CarrierData a η χ h r C U) (hr : r ≤ a.σ/2)
    (hx : cut a η ≤ tStar a η-h)
    (hi : Early a η (slow a η B) (gate a η) L)
    (hg : (patchCost r C*minSize a B H)*η ≤ 1) :
    Ball a η (slow a η B) (gate a η) r (Iteration.size a L) (seed a η U) := by
  intro z hz j
  let t := time a η z
  have he := hc.small.1
  have ht : t.re ≤ cut a η := time_le he (e := cut a η) hz
  have hw := W_pos a t
  have hv := E_pos a η r j
  have hp := patchCost_pos hc.width hc.pos
  have hf := F_pos he a (slow a η B) z
  have hm := scale_lower ha he hb hs t
  rw [show Initial.sectionTime a η t = z from section_time a he z] at hm
  have hq := hc.patch_bound (ht.trans hx) ⟨hc.width.le,le_rfl⟩ j
  have hh : ‖(Real.sqrt η:ℂ) * patch a η U t j‖ ≤ Cells.envelope a η (slow a η B) r z j := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),envelope_eq]
    apply le_add_of_nonneg_of_le (P_pos he ..).le
    apply (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _)).trans
    have ha₁ := first_correction ha hc.small ht
    calc
      _ = patchCost r C*(Real.sqrt η*W a t)*Real.exp (2*a.M*t.re)*E a η r j := by ring
      _ ≤ patchCost r C*(minSize a B H*F a η (slow a η B) z)*η*E a η r j := by
        have hM : 0 < minSize a B H := Real.exp_pos _
        gcongr
      _ = (patchCost r C*minSize a B H*η)*(F a η (slow a η B) z*E a η r j) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hg
  apply (norm_add_le_of_le (hi.linear ha ⟨hc.width.le,hr⟩ z hz j) hh).trans_eq
  rw [Iteration.size,add_mul,one_mul]

end Late.Wide
end DelayedHopf
