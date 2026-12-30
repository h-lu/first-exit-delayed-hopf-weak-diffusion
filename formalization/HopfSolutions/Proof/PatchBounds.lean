module

public import HopfSolutions.Proof.CorrectedTrace

/-! The projected correction has a spare spatial derivative. The same seed satisfies the early invariant bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open DiskFlow Cells
variable {a : Data} {η χ h r C b B e H L : ℝ} {U : Pair} {t : ℂ}
  {i : Side} {j : ℤ} {u : Trace}

def patchCost (r C : ℝ) := C*(1+1/r)*embed (2*r)
lemma patchCost_pos (hr : 0 < r) (hc : 0 < C) : 0 < patchCost r C := by
  have := embed_pos (mul_pos zero_lt_two hr)
  unfold patchCost
  positivity

lemma spend (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (1+x)*Real.exp (-(8*r)*x) ≤ (1+1/r)*Real.exp (-(2*r)*x) := by
  have hi : x ≤ 1/r * Real.exp (r*x) := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hr]
    linarith only [Real.add_one_le_exp (r*x)]
  have hf : 1+x ≤ (1+1/r)*Real.exp (r*x) := by
    rw [add_mul,one_mul]
    exact add_le_add (Real.one_le_exp (by positivity)) hi
  apply (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le).trans
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  linarith [mul_nonneg hr.le hx]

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

lemma first_correction (ha : a.Valid) (he : η ∈ Ioc 0 1) (ht : t.re ≤ Contour.cut a η) :
    Real.exp (2*a.M*t.re) ≤ η := by
  have hh := first_size ha he.1 he.2 ht
  have hs := hh.trans (pow_le_pow_of_le_one he.1.le he.2 (by decide : 1 ≤ 4))
  rw [pow_one] at hs
  rw [mul_assoc,two_mul,Real.exp_add]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (hs.trans he.2)).trans hs


lemma small_const (C : ℝ) : ∀ᶠ η in 𝓝[>] (0:ℝ), C*η ≤ 1 := by
  have h : Tendsto (fun η => C*η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using eta_tendsto.const_mul C
  exact h.eventually (ge_mem_nhds zero_lt_one)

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

end Late
end DelayedHopf
