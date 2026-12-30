module

public import HopfSolutions.Proof.CellEmbedding

/-! Convolution with two separate majorants. The pure source term retains its own exponential cost. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Cells


open Wiener
variable {t w : ℤ → ℝ} {f g : ℤ → ℂ} {K x y u v : ℝ}

structure Mixed (t w : ℤ → ℝ) (K : ℝ) : Prop where
  one : 1 ≤ K
  lo : Cover t K
  hi : Cover w K
  bound : ∀ i, t i ≤ K*w i

lemma Mixed.pos (h : Mixed t w K) : 0 < K := zero_lt_one.trans_le h.one

def mix (a : Data) := max (max 1 (32*totalMass)) (max alg (embed a.σ))

lemma mix_one (a : Data) : 1 ≤ mix a := (le_max_left ..).trans (le_max_left ..)
lemma mix_pos (a : Data) : 0 < mix a := zero_lt_one.trans_le (mix_one _)
lemma embed_mix (a : Data) : embed a.σ ≤ mix a := (le_max_right ..).trans (le_max_right ..)

lemma source_mixed {a : Data} {η r : ℝ} (ha : a.Valid) (hn : 0 < N a η)
    (hr : r ∈ Icc 0 (a.σ/2)) : Mixed (Contour.base a) (E a η r) (mix a) := by
  exact ⟨mix_one a,(source_cover ha).mono ((le_max_right ..).trans (le_max_left ..)),
    (E_cover hn hr.1).mono ((le_max_left ..).trans (le_max_right ..)),
    fun j => (base_in_E ha hn hr j).trans (mul_le_mul_of_nonneg_right
      (embed_mix a) (E_pos ..).le)⟩

def Blend (t w : ℤ → ℝ) (f : ℤ → ℂ) (x y : ℝ) :=
  ∀ i, ‖f i‖ ≤ x*t i + y*w i

lemma Mixed.coarse (h : Mixed t w K) (hx : 0 ≤ x) (hf : Blend t w f x y) (j : ℤ) :
    ‖f j‖ ≤ (x*K+y)*w j := by
  rw [add_mul,mul_assoc]
  exact (hf _).trans (add_le_add (mul_le_mul_of_nonneg_left (h.bound _) hx) le_rfl)

lemma Mixed.product (h : Mixed t w K) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : Blend t w f x y) (hg : Blend t w g u v) (i j : ℤ) :
    ‖f i*g j‖ ≤ x*u*(t i*t j)+(K*x*v+K*y*u+y*v)*(w i*w j) := by
  have ht := h.lo.pos i
  have hw := h.hi.pos i
  have hh := h.hi.pos j
  rw [norm_mul]
  apply (mul_le_mul (hf i) (hg j) (norm_nonneg _) (by positivity)).trans
  have h₁ := mul_le_mul_of_nonneg_right (h.bound i) (show 0 ≤ x*v*w j by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (h.bound j) (show 0 ≤ y*u*w i by positivity)
  linarith only [h₁,h₂]

lemma Mixed.conv (h : Mixed t w K) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : Blend t w f x y) (hg : Blend t w g u v) :
    Blend t w (DelayedHopf.conv f g) (x*u*K) ((K*x*v+K*y*u+y*v)*K) := by
  intro n
  have hk := h.pos
  have hh := ((h.lo.fiber n).mul_left (x*u)).add
    ((h.hi.fiber n).mul_left (K*x*v+K*y*u+y*v))
  have hi (p : Fiber n) := h.product hx hy hu hv hf hg p.val.1 p.val.2
  have hs : Summable (fun p : Fiber n => f p.val.1*g p.val.2) :=
    hh.summable.of_norm_bounded hi
  rw [conv_fiber]
  apply (hs.hasSum.norm_le_of_bounded hh hi).trans
  rw [mul_assoc (x*u),mul_assoc (K*x*v+K*y*u+y*v)]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.lo.prod n) (by positivity))
    (mul_le_mul_of_nonneg_left (h.hi.prod n) (by positivity))

lemma Mixed.increase (h : Mixed t w K) (hf : Blend t w f x y) (hx : x ≤ u) (hy : y ≤ v) :
    Blend t w f u v :=
  fun i => (hf i).trans (add_le_add
    (mul_le_mul_of_nonneg_right hx (h.lo.pos _).le)
    (mul_le_mul_of_nonneg_right hy (h.hi.pos _).le))

lemma Mixed.star (h : Mixed t w K) (hf : Blend t w f x y) :
    Blend t w (fun i => conj (f (-i))) x y := by
  intro i
  simpa only [Complex.norm_conj,h.lo.even,h.hi.even] using hf (-i)

lemma Blend.mul (hf : Blend t w f x y)
    {b : ℂ} {d : ℝ} (hb : ‖b‖ ≤ d) : Blend t w (fun i => b*f i) (d*x) (d*y) := by
  intro i
  rw [norm_mul,mul_assoc,mul_assoc,← mul_add]
  exact mul_le_mul hb (hf i) (norm_nonneg _) ((norm_nonneg _).trans hb)

end Cells
end DelayedHopf
