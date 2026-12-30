module

public import HopfSolutions.Proof.MobileChart

/-! Outer bounds and matching throughout the overlap, including neighboring translated times. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Mobile

open Branch Taylor Carrier DelayedHopf.Field
variable {a : Data} {η χ χ₀ r R K B C H θ δ ε R₀ : ℝ} {t z w e : ℂ}
variable {i : Channel} {j : Side} {Y X : Space} {A : Waves} {W : Space → Factors}
variable {u v h b D : Quad} {y : ℝ} {f g : ℝ → ℂ} {n m : ℕ}
variable {L N : ℝ} {U : ℝ → Quad}

variable {p : Patch} {κ ρ σ : ℝ}
open Outer

lemma outer_piece (hχ : |χ| ≤ χ₀) (he : 0 < η) (hr : 0 < r) (hu : r ≤ 1)
    (hB : 0 < B) (h : PairBox a η χ W X t R₀ H B)
    (hH : 0 < H) (hw : Disk R₀ (H/2) (fun x => w+clock a η X x-t)) (v : Quad) :
    Piece a η χ W v X .outer w R₀ r (max B (price a χ₀ B)) := by
  let M := max B (price a χ₀ B)
  have hm : 0 < M := lt_max_of_lt_left hB
  have hs : Real.sqrt r ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
  have hd : M ≤ M/Real.sqrt r :=
    (le_div_iff₀ (Real.sqrt_pos.mpr hr)).mpr (mul_le_of_le_one_right hm.le hs)
  refine ⟨(along_box h.1 hw (half_le_self hH.le)).1,fun i j =>
    (along_pair h hw hH i j).mono le_rfl ((le_max_left ..).trans hd),?_⟩
  intro i j
  have hu' := (quintic (a := a) (U := fun x => extended a W (X+(x:Space)) (w+clock a η X x))
    hχ (along_pair h hw hH) i j).scale (-(η:ℂ))
  apply (hu'.mono le_rfl ?_).congr
  · intro x _
    simp [rest,speed,model]
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
  have hc : r^2*Real.sqrt r ≤ weight η r := by
    have hb : r^2 ≤ r := by nlinarith
    exact ((mul_le_of_le_one_right (sq_nonneg r) hs).trans hb).trans (weight_radius hr hu η)
  rw [div_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ η*M*(r^2*Real.sqrt r) := by gcongr; exact le_max_right ..
    _ ≤ η*M*weight η r := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by unfold M; ring


lemma Piece.mono (h : Piece a η χ W v X p t R r B)
    (he : 0 < η) (hr : 0 < r) (hd : R₀ ≤ R) (hk : B ≤ K) :
    Piece a η χ W v X p t R₀ r K := by
  refine ⟨fun _ hx => h.domain _ (hx.trans hd),fun i j => (h.size i j).mono hd
    (div_le_div_of_nonneg_right hk (Real.sqrt_nonneg _)),fun i j =>
      (h.residual i j).mono hd ?_⟩
  have := weight_pos hr η
  gcongr

lemma Core.mono (h : Core a η χ W v X p t R σ r B) (hh : δ ≤ σ)
    (he : 0 < η) (hr : 0 < r) (hd : R₀ ≤ R) (hk : B ≤ K) :
    Core a η χ W v X p t R₀ δ r K := by
  have hc := div_le_div_of_nonneg_right hk (Real.sqrt_nonneg r)
  exact ⟨fun w hw => (h.localData w (hw.trans hh)).mono he hr hd hk,h.side,h.slit,h.norm,
    fun _ hx => h.diag _ (hx.trans hd),
    fun i j => (h.cost i j).mono hd hc,
    fun i j => (h.lead i j).mono hd (mul_le_mul_of_nonneg_right hc (weight_pos hr η).le)⟩


lemma match_upper (hi : Inputs a η X R₀ K) (hb : PairBox a η χ W X t R C B)
    (hcone : Cone a r (shiftedGap a η χ X t)) (he : 0 < η)
    (hc : |χ| ≤ χ₀) (hg : |gammaShift a χ| ≤ H) (hv : ∀ i j, ‖v i j‖ ≤ L)
    (hd : 0 < δ) (hl : δ ≤ r) (hr : r ≤ 1) (hC : 0 < C)
    (hε : η*H*(5-Real.log δ) ≤ C/4) (hR : R ≤ R₀)
    (hw : Disk R (C/2) (fun x => w+clock a η X x-t)) (hw' : ‖w-t‖ ≤ a.p/16*r) (i j) :
    Disk R (joinCost a χ₀ K H L δ B (C/2)*η)
      (fun x => model a η χ W v (X+(x:Space)) (w+clock a η X x) .upper i j -
        model a η χ W v (X+(x:Space)) (w+clock a η X x) .outer i j) := by
  have hp := hcone.pos
  have hk := hi.cap
  have hf : Disk R (a.p/8*r) (fun x => offset a η χ X w x-shiftedGap a η χ X t) := by
    simp only [offset_eq]
    apply (disk_const R _).mono le_rfl
    rw [shiftedGap,shiftedGap,sub_sub_sub_cancel_left,norm_sub_rev]
    linarith [mul_pos hi.valid.p_pos hp]
  have ht := change_pair hb hC hw (translate_disk hcone he hg hd hl hr hf) hε i j
  have hu := (hcone.disk_inv hf).mono le_rfl (div_le_div_of_nonneg_left zero_le_two hd hl)
  have hn := diagBound_pos a χ₀ hk
  have hw := (hi.diag_disk hc hR hcone hf i j).mono le_rfl
    (div_le_div_of_nonneg_left hn.le (Real.sqrt_pos.mpr hd) (Real.sqrt_le_sqrt hl))
  have hq := ht.add ((((hu.scale (η:ℂ)).mul hw)).mul
    ((disk_const R (v i j)).mono le_rfl (hv i j)))
  apply (hq.mono le_rfl ?_).congr
  · intro x _
    simp only [model,upperModel,shiftedArg,translate,offset,div_eq_mul_inv]
    ring
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,joinCost]
  exact le_of_eq (by ring)

end Mobile
end DelayedHopf
