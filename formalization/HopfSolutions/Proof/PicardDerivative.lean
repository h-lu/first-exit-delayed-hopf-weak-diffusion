module

public import HopfSolutions.Proof.PicardCauchy

/-! Spatial differentiation at the radius scale preserves the uniform order on smaller disks. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Picard

open Metric Persist
variable {a : Data} {η χ s t r R x y v δ A B C D H K M P : ℝ}
variable {X : Space} {f g : ℂ → ℂ} {u : Trajectory} {z w : ℂ} {n m : ℕ}

variable {d : Frame} {l : Filter Frame} {F G U W V : Family}

lemma Size.gradient (h : Size l r n F) (hf : Regular l r F) (hr : R < r) :
    Size l R n (dz F) := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨B/(r-R),div_pos hB (sub_pos.mpr hr),?_⟩
  filter_upwards [hb,hf] with d hd hh t ht z hz
  exact (cauchy hr hh hd ht hz).trans_eq (by ring)

lemma Regular.gradient (hf : Regular l r F) (h : Size l r n F) :
    Regular l r (dz F) := by
  obtain ⟨_,_,hb⟩ := h
  filter_upwards [hb,hf] with d hd hh
  exact ⟨fun _ ht _ hz => analyticAt_const.mul (hh.space _ ht _ hz).deriv,
    fun _ hz => continuousOn_const.mul (hh.deriv_time hd hz)⟩

lemma dz_sub (hf : Regular l r F) (hg : Regular l r G) :
    ∀ᶠ d in l, ∀ t ∈ (life d.η), ∀ z ∈ patch d r,
      dz (F-G) d t z = (dz F-dz G) d t z := by
  filter_upwards [hf,hg] with d hf' hg' t ht z hz
  simp only [dz,Pi.sub_apply,deriv_sub (hf'.space _ ht _ hz).differentiableAt
    (hg'.space _ ht _ hz).differentiableAt,mul_sub]

lemma Size.dz_sub (h : Size l r n (F-G)) (hf : Regular l r F) (hg : Regular l r G)
    (hr : R < r) : Size l R n (dz F-dz G) :=
  (h.gradient (hf.sub hg) hr).congr ((Picard.dz_sub hf hg).mono
    fun _ hs _ ht _ hz => hs _ ht _ (patch_mono hr.le hz))

end Picard
end DelayedHopf
