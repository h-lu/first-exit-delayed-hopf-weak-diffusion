module

public import HopfSolutions.Proof.LapEquations

/-! Estimates for the common remainder order in the odd system. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Drift

open Bromwich
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x y v t s r α ν B C D L K : ℝ} {w b c z : ℂ} {n : ℤ}
variable {P Q R S : Spectrum} {f g : ℝ → ℂ} {F G : ℝ → E}

def Err (F : ℝ → E) := ∃ D ≥ (0:ℝ), ∀ᶠ x in 𝓝[>] (0:ℝ), ‖F x‖ ≤ D*Arc.pow7 x

lemma small : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo (0:ℝ) 1 :=
  Ioo_mem_nhdsGT zero_lt_one

omit [NormedSpace ℂ E] in
lemma Err.add (h : Err F) (k : Err G) : Err (fun x => F x + G x) := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨C,hC,k⟩ := k
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [h,k] with x hx hy
  rw [add_mul]
  exact (norm_add_le ..).trans (add_le_add hx hy)

omit [NormedSpace ℂ E] in
lemma Err.sub (h : Err F) (k : Err G) : Err (fun x => F x - G x) := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨C,hC,k⟩ := k
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [h,k] with x hx hy
  rw [add_mul]
  exact (norm_sub_le ..).trans (add_le_add hx hy)

lemma Err.smul (h : Err F) (z : ℂ) : Err (fun x => z • F x) := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨‖z‖*B,by positivity,?_⟩
  filter_upwards [h] with x hx
  rw [norm_smul,mul_assoc]
  gcongr

lemma Err.mul (h : Err f) (z : ℂ) : Err (fun x => z * f x) := h.smul z

omit [NormedSpace ℂ E] in
lemma Err.congr (h : Err F) (he : ∀ᶠ x in 𝓝[>] (0:ℝ), F x = G x) : Err G := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B,hB,?_⟩
  filter_upwards [h,he] with x hx hy
  rwa [← hy]

lemma Err.mode {A : Spectrum} (h : Err A) (n : ℤ) : Err (fun x => A x n) := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with x hx
  exact (Arc.coord _ _).trans hx

omit [NormedSpace ℂ E] in
lemma uniform {d : ℝ → ℝ} (hd : MonotoneOn d (Ici 0)) (hd₀ : d 0 = 0)
    (h : ∀ᶠ x in 𝓝[>] (0:ℝ), ‖F x‖ ≤ B*d x) (hB : 0 ≤ B) (h₀ : F 0 = 0) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) x, ‖F t‖ ≤ B*d x := by
  obtain ⟨u,hu,hU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT hu] with x hx t ht
  refine le_trans (b := B*d t) ?_ (mul_le_mul_of_nonneg_left (hd ht.1 hx.1.le ht.2) hB)
  rcases ht.1.eq_or_lt with he|he
  · simp [← he,hd₀,h₀]
  exact hU ⟨he,ht.2.trans_lt hx.2⟩

omit [NormedSpace ℂ E] in
lemma Err.uniform (h : Err F) (h₀ : F 0 = 0) :
    ∃ D ≥ (0:ℝ), ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) x, ‖F t‖ ≤ D*Arc.pow7 x := by
  obtain ⟨D,hD,h⟩ := h
  exact ⟨D,hD,Drift.uniform (fun _ hu _ _ hh => Real.rpow_le_rpow hu hh (by norm_num))
    (Real.zero_rpow (by norm_num)) h hD h₀⟩

lemma rate_sq (hx : 0 ≤ x) : baseRate x * baseRate x = Arc.pow7 x := by
  unfold baseRate Arc.pow7
  rw [← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]
  norm_num

lemma rate_le (hx : x ∈ Icc (0:ℝ) 1) : baseRate x ≤ 1 :=
  Real.rpow_le_one hx.1 hx.2 (by norm_num)

lemma le_rate (hx : x ∈ Icc (0:ℝ) 1) : x ≤ baseRate x := by
  simpa only [Real.rpow_one,baseRate] using
    Real.rpow_le_rpow_of_exponent_ge' hx.1 hx.2 (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num : (7/8:ℝ) ≤ 1)

lemma rate_nn (hx : 0 ≤ x) : 0 ≤ baseRate x := Real.rpow_nonneg hx _

end Drift
end DelayedHopf
