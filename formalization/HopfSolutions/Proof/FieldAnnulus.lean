module

public import HopfSolutions.Proof.FieldOutside

/-! Matching the comparison formulas on a closed annulus without discarding the time translation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Field

open Branch Taylor Carrier

variable {a : Data} {η χ χ₀ r R K B C H θ δ ε R₀ : ℝ} {t z w e : ℂ}
variable {i : Channel} {j : Side} {Y X : Space} {A : Waves} {W : Space → Factors}
variable {u v h b D : Quad} {y : ℝ} {f g : ℝ → ℂ} {n m : ℕ}
variable {L N : ℝ} {U : ℝ → Quad}

variable {p : Patch}


open Outer

lemma restrict_box (h : Box a η χ W X t R H B) (hr : R₀ ≤ R) :
    Box a η χ W X t R₀ H B := by
  obtain ⟨f,hf,hg,hh⟩ := h.chart
  exact ⟨f,fun z hz => hf z (hz.trans hr),fun x hx => hg x (hx.trans hr),
    fun hp hq hz => hh hp hq (hz.trans hr)⟩

def translate (a : Data) (η χ : ℝ) (w : ℂ) :=
  (η:ℂ)*gammaShift a χ*Complex.log (1/w)

lemma translate_disk (h : Cone a r z) (he : 0 < η) (hg : |gammaShift a χ| ≤ H)
    (hd : 0 < δ) (hl : δ ≤ r) (hr : r ≤ 1)
    (hf : Disk R (a.p/8*r) (fun x => f x-z)) :
    Disk R (η*H*(5-Real.log δ)) (fun x => translate a η χ (f x)) := by
  apply hf.shift (φ := translate a η χ) (f := f)
  intro w hw
  have hs := (h.safe hw).1
  have hs' : translate a η χ =ᶠ[𝓝 w] fun v => (η:ℂ)*gammaShift a χ*(-Complex.log v) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hs] with v hv
    rw [translate,one_div,Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hv)]
  refine ⟨(analyticAt_const.mul (Geometry.log_analytic hs).neg).congr hs'.symm,?_⟩
  rw [hs'.self_of_nhds,norm_mul,norm_mul,norm_neg,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos he]
  refine mul_le_mul (mul_le_mul_of_nonneg_left hg he.le) ?_ (norm_nonneg _)
    (mul_nonneg he.le ((abs_nonneg _).trans hg))
  have hh := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
  rw [Complex.log_re,h.norm,abs_of_nonpos (Real.log_nonpos h.pos.le hr),Complex.log_im] at hh
  have hx := mul_le_mul_of_nonneg_left hw (by have := h.pos; positivity : 0 ≤ 2/r)
  rw [show 2/r*(a.p/8*r)=a.p/4 by have := h.pos; field_simp; ring] at hx
  apply (norm_le_norm_sub_add _ (Complex.log z)).trans
  linarith [Real.log_le_log hd hl,Complex.abs_arg_le_pi z,Real.pi_lt_four,h.valid.p_lt_one,h.log_diff hw]

def joinCost (a : Data) (χ₀ K H L δ B C : ℝ) :=
  B/(C/2)*H*(5-Real.log δ) + 2/δ*(diagBound a χ₀ K/Real.sqrt δ)*L

lemma join_upper (hi : Inputs a η X R₀ K) (hb : PairBox a η χ W X t R C B)
    (hcone : Cone a r (shiftedGap a η χ X t)) (he : 0 < η)
    (hc : |χ| ≤ χ₀) (hg : |gammaShift a χ| ≤ H) (hv : ∀ i j, ‖v i j‖ ≤ L)
    (hd : 0 < δ) (hl : δ ≤ r) (hr : r ≤ 1) (hC : 0 < C)
    (hε : η*H*(5-Real.log δ) ≤ C/2) (hR : R ≤ portion a R₀ K*r) (i j) :
    Disk R (joinCost a χ₀ K H L δ B C*η)
      (fun x => model a η χ W v (X+(x:Space)) t .upper i j -
        model a η χ W v (X+(x:Space)) t .outer i j) := by
  have hp := hcone.pos
  have hk := hi.cap
  have hs : R ≤ R₀ := by
    have := hi.pos
    exact hR.trans ((mul_le_of_le_one_right (portion_pos hi.valid hi.pos hk).le hr).trans
      ((min_le_left ..).trans (half_le_self this.le)))
  have hf := (hi.local_gap hp hr (χ := χ) (t := t) rfl).self_of_nhds.mono hR
    (show a.p/16*r ≤ a.p/8*r by linarith [mul_pos hi.valid.p_pos hp])
  have ht := hb.translate hC (translate_disk hcone he hg hd hl hr hf) hε i j
  have hu := (hcone.disk_inv hf).mono le_rfl (div_le_div_of_nonneg_left zero_le_two hd hl)
  have hn := diagBound_pos a χ₀ hk
  have hw := (hi.diag_disk hc hs hcone hf i j).mono le_rfl
    (div_le_div_of_nonneg_left hn.le (Real.sqrt_pos.mpr hd) (Real.sqrt_le_sqrt hl))
  have hq := ht.add ((((hu.scale (η:ℂ)).mul hw)).mul
    ((disk_const R (v i j)).mono le_rfl (hv i j)))
  apply (hq.mono le_rfl ?_).congr
  · intro x _
    simp only [model,upperModel,shiftedArg,translate,gapShift,div_eq_mul_inv]
    ring
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,joinCost]
  exact le_of_eq (by ring)

end Field
end DelayedHopf
