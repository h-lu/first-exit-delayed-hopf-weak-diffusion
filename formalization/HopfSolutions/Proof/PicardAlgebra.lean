module

public import HopfSolutions.Proof.PicardSize

/-! Product and reflection estimates for scalar analytic families. -/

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

def rev (F : Family) : Family := fun d t => mirror (F d t)

def pair (F : Family) := F+rev F

def fixed (c : ℂ) : Family := fun _ _ _ => c

lemma fixed_size (l r c) : Size l r 0 (fixed c) := by
  refine ⟨‖c‖+1,by positivity,Eventually.of_forall (fun d _ _ _ _ => ?_)⟩
  rw [scale_zero,mul_one]
  exact le_add_of_nonneg_right zero_le_one

namespace Size

lemma one (l r) : Size l r 0 1 := fixed_size l r 1

variable (h : Size l r n F)
include h

lemma add (hg : Size l r n G) : Size l r n (F+G) := by
  obtain ⟨B,hb,hf⟩ := h
  obtain ⟨C,hc,hg⟩ := hg
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [hf,hg] with d hd he t ht z hz
  rw [add_mul]
  exact (norm_add_le ..).trans (add_le_add (hd _ ht _ hz) (he _ ht _ hz))

lemma neg : Size l r n (-F) := by
  obtain ⟨B,hb,hf⟩ := h
  refine ⟨B,hb,?_⟩
  filter_upwards [hf] with d hd t ht z hz
  simpa only [Pi.neg_apply,norm_neg] using hd _ ht _ hz

lemma sub (hg : Size l r n G) : Size l r n (F-G) := by
  rw [sub_eq_add_neg]
  exact h.add hg.neg

lemma mul (hg : Size l r m G) : Size l r (n+m) (F*G) := by
  obtain ⟨B,hb,hf⟩ := h
  obtain ⟨C,hc,hg⟩ := hg
  refine ⟨B*C,by positivity,?_⟩
  filter_upwards [hf,hg] with d hd he t ht z hz
  simp only [Pi.mul_apply,norm_mul,scale_add]
  exact (mul_le_mul (hd _ ht _ hz) (he _ ht _ hz) (norm_nonneg _)
    (mul_nonneg hb.le (scale_pos d n).le)).trans_eq (by ring)

lemma left (hg : Size l r 0 G) : Size l r n (G*F) := by
  simpa only [zero_add] using hg.mul h

lemma right (hg : Size l r 0 G) : Size l r n (F*G) := h.mul hg

lemma reflected : Size l r n (rev F) := by
  obtain ⟨B,hb,hf⟩ := h
  refine ⟨B,hb,?_⟩
  filter_upwards [hf] with d hd t ht z hz
  rw [rev,mirror_norm]
  exact hd _ ht _ (patch_conj hz)

lemma paired : Size l r n (pair F) := h.add h.reflected

end Size

end Picard
end DelayedHopf
