module

public import HopfSolutions.Proof.LatePropagator

/-! Moving spatial width compensating for the carrier slope on horizontal segments. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open Contour Initial Cells DiskFlow
variable {a : Data} {η B e r c l : ℝ} {t : ℂ} {j : ℤ}

def width (a : Data) (η r c : ℝ) (t : ℂ) := r-c*η*(t.re-cut a η)

def Narrows (a : Data) (η B r c : ℝ) :=
  ∀ e t, t ∈ region a η B e → c*η*(t.re-cut a η) ≤ min (r/2) 1

lemma narrows (ha : a.Valid) (hr : 0 < r) (hc : 0 < c) (B : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Narrows a η B r c := by
  have hu : Tendsto (fun η => c*(η*B+cutDepth a*(η*L η))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((eta_tendsto.mul_const B).add (tendsto_eta_L.const_mul (cutDepth a))).const_mul c
  filter_upwards [eta_small,hu.eventually (ge_mem_nhds (lt_min (half_pos hr) zero_lt_one))]
    with η he hg e t ht
  unfold cut
  linarith only [hg,mul_le_mul_of_nonneg_left (width_re ha ht) (mul_pos hc he.1).le]

lemma range_width (he : 0 < η) (hc : 0 < c) (h : Narrows a η B r c)
    (ht : t ∈ region a η B e) : width a η r c t ∈ Icc (r/2) r := by
  unfold width
  exact ⟨by linarith [(le_min_iff.mp (h e t ht)).1],
    sub_le_self _ (mul_nonneg (mul_pos hc he).le (sub_nonneg.mpr ht.1))⟩

@[simp] lemma width_conj (a : Data) (η r c : ℝ) (t : ℂ) :
    width a η r c (conj t) = width a η r c t := by simp [width]

lemma width_back (a : Data) (η r c α l : ℝ) (t : ℂ) :
    width a η r c (back t α l) = width a η r c t + c*η*l := by
  rw [width,width,back_re]
  ring

lemma E_back (he : 0 < η) (hc : 0 < c) (hl : 0 ≤ l)
    (a : Data) (r α : ℝ) (t : ℂ) (j : ℤ) :
    E a η (width a η r c (back t α l)) j ≤ E a η (width a η r c t) j := by
  rw [width_back]
  exact E_mono (le_add_of_nonneg_right (by positivity)) _ _ _

lemma horizontal (ha : a.Valid) (he : 0 < η) (hc : 0 < c) (h : Narrows a η B r c)
    (ht : t ∈ region a η B e) (hl : l ∈ Icc 0 (t.re-cut a η))
    (hg : ‖generator a η j t-a.lam‖ ≤ c*η*(1+depth a η j)) :
    ‖kernel a η j t 0 l‖ * (W a (back t 0 l)*E a η (width a η r c (back t 0 l)) j) ≤
      Real.exp 1 * (W a t*E a η (width a η r c t) j) := by
  have h₁ := prop_le ha he t (show |(0:ℝ)| ≤ a.q by simpa using (q_pos ha).le) l j
  have h₂ : (generator a η j t).re = U a (omega a η j) (sectionTime a η t) / η := by
    simp [generator,Complex.div_ofReal_re,zeta,U]
    ring
  have h₃ := (Complex.re_le_norm _).trans hg
  rw [Complex.sub_re,h₂,show a.lam.re = a.M by simp [Data.lam]] at h₃
  have h₄ : c*η*l ≤ 1 := (mul_le_mul_of_nonneg_left hl.2 (mul_pos hc he).le).trans
    (le_min_iff.mp (h e t ht)).2
  apply (mul_le_mul_of_nonneg_right h₁ (mul_pos (Real.exp_pos _) (E_pos ..)).le).trans
  rw [← W_horizontal a t l,width_back,E,E]
  rw [show ∀ x y z w : ℝ, x*(y*(z*w)) = x*z*(y*w) by intros; ring,
    show ∀ x y z v w : ℝ, x*(y*z*(v*w)) = x*y*v*(z*w) by intros; ring]
  apply mul_le_mul_of_nonneg_right _ (mul_pos (Real.exp_pos _) (bare_pos ..)).le
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,zero_mul,sub_zero,
    mul_div_right_comm]
  linarith only [h₄,mul_le_mul_of_nonneg_right h₃ hl.1]

end Late
end DelayedHopf
