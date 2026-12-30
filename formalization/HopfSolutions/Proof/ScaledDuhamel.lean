module

public import HopfSolutions.Proof.Shrinking

/-! Rescaling of the reflected cubic and the contour identity on any terminal segment. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open Contour Initial Cells DiskFlow
variable {a : Data} {η B e l α : ℝ} {t β : ℂ} {j : ℤ} {u : Trace}

lemma conv_scale (f g : ℤ → ℂ) (x y : ℂ) (j : ℤ) :
    conv (fun k => x*f k) (fun k => y*g k) j = x*y*conv f g j := by
  rw [Wiener.conv_fiber,Wiener.conv_fiber,← tsum_mul_left]
  exact tsum_congr (fun _ => by ring)

lemma forcing_scale (he : 0 < η) (a : Data) (β : ℂ) (u : Trace) (t : ℂ) (j : ℤ) :
    Cells.forcing β u j (sectionTime a η t) =
      (Real.sqrt η:ℂ)^3 * Cells.forcing β (scaled a η u) j t := by
  have hu : u (sectionTime a η t) = fun k => (Real.sqrt η:ℂ)*scaled a η u t k :=
    funext fun _ => (scaled_mul he ..).symm
  have hv : (fun k => conj (u (conj (sectionTime a η t)) (-k))) =
      (fun k => (Real.sqrt η:ℂ)*conj (scaled a η u (conj t) (-k))) := by
    ext1 k
    rw [← section_conj,← scaled_mul he a u (conj t) (-k),map_mul,Complex.conj_ofReal]
  unfold Cells.forcing react
  rw [hu,hv,funext (conv_scale _ _ _ _),conv_scale]
  ring

lemma step_error (he : 0 < η) (a : Data) (β : ℂ) (U : Pair) (u : Trace) (t : ℂ) (j : ℤ) :
    difference a η U (Iteration.picard a η β u) t j =
      scaled a η (Iteration.response a η β u) t j - patch a η U t j := by
  rw [difference,patch_add he]
  simp only [scaled,Iteration.picard,add_div]
  ring

def integrand (a : Data) (η : ℝ) (β : ℂ) (u : Trace) (j : ℤ) (t : ℂ) (α l : ℝ) :=
  Contour.along α * kernel a η j t α l * Cells.forcing β (scaled a η u) j (back t α l)

lemma walk_section (a : Data) (η α y : ℝ) (t : ℂ) :
    walk (sectionTime a η t) ((η:ℂ)^3 * Contour.along α) y = sectionTime a η (back t α y) := by
  unfold walk back sectionTime
  ring

lemma scale_integrand (he : 0 < η) (a : Data) (β : ℂ) (u : Trace) (j : ℤ)
    (t : ℂ) (α y : ℝ) :
    (η:ℂ)^3 * Contour.along α * (K a η j (sectionTime a η t) (sectionTime a η (back t α y)) *
      Cells.forcing β u j (sectionTime a η (back t α y))) / (eps η:ℂ) / (Real.sqrt η:ℂ) =
      integrand a η β u j t α y := by
  rw [forcing_scale he,integrand,kernel,eps,Complex.ofReal_pow]
  have hη := Complex.ofReal_ne_zero.mpr he.ne'
  have hr := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr he).ne'
  have hp : (Real.sqrt η:ℂ)^2 = η := by exact_mod_cast Real.sq_sqrt he.le
  rw [pow_succ (Real.sqrt η:ℂ) 2,hp]
  field_simp

lemma duhamel (ha : a.Valid) (he : 0 < η) (hb : Apex a (slow a η B))
    (hx : -a.T ≤ slow a η e) (hg : 0 ≤ Iteration.gate a η)
    (hf : Approximable (slab a η B e) (Cells.forcing β u j))
    (ht : t ∈ region a η B e) (hα : |α| ≤ a.q) (hl : l ∈ Icc 0 (t.re-cut a η)) :
    scaled a η (Iteration.response a η β u) t j =
      kernel a η j t α l * scaled a η (Iteration.response a η β u) (back t α l) j +
        ∫ y in (0:ℝ)..l, integrand a η β u j t α y := by
  have hw : ∀ y ∈ Icc 0 l, walk (sectionTime a η t) ((η:ℂ)^3 * Contour.along α) y ∈ slab a η B e := by
    intro y hy
    rw [walk_section]
    exact region_slab ha he hb hg (back_region ht hα ⟨hy.1,hy.2.trans hl.2⟩)
  simp only [scaled,Iteration.response]
  rw [J_step ha hb hx hf hl.1 hw η j,walk_section,add_div,add_div,piece,
    ← intervalIntegral.integral_div,← intervalIntegral.integral_div]
  congr 1
  · unfold kernel
    ring
  exact intervalIntegral.integral_congr (fun y _ => by rw [walk_section,scale_integrand he])

end Late
end DelayedHopf
