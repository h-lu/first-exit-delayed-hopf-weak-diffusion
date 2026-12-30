module

public import HopfSolutions.Proof.PicardSpatial

/-! The neutral integral costs eight eighth powers, while radial damping costs none. -/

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
variable {k b : ℝ} {κ : Frame → ℝ} {φ ψ : ℝ → ℂ}

def rate (a : Data) (d : Frame) := 2*(plateau a d.η)
def free (F : Family) := convolve 0 F
def damp (a : Data) (F : Family) := convolve (rate a) F

lemma rate_le (ha : a.Valid) (d : Frame) : a.p ≤ rate a d := by
  unfold rate
  linarith only [ha.p_pos,ha.plateau_gt d.small.1]

lemma Regular.free (h : Regular l r F) (hb : Size l r n F) : Regular l r (Picard.free F) := by
  obtain ⟨_,_,ht⟩ := hb
  exact (h.and ht).mono fun _ ⟨hf,hg⟩ => regular_convolution hf hg le_rfl

lemma Regular.damp (h : Regular l r F) (hb : Size l r n F) (ha : a.Valid) :
    Regular l r (Picard.damp a F) := by
  obtain ⟨_,_,ht⟩ := hb
  exact (h.and ht).mono fun d ⟨hf,hg⟩ => regular_convolution hf hg
    (ha.p_pos.le.trans (rate_le ha d))

lemma Size.free (h : Size l r (n+8) F) : Size l r n (Picard.free F) := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with d hd t ht z hz
  apply (duhamel_linear (k := (0:Frame → ℝ) d) le_rfl ht.1
    (φ := fun s => F d s z) (fun s hs => hd s ⟨hs.1,hs.2.trans ht.2⟩ z hz)).trans
  apply (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hB.le (scale_pos d _).le)).trans_eq
  rw [scale_add,scale_eight]
  have he := d.small.1
  field_simp

lemma Size.damp (h : Size l r n F) (ha : a.Valid) : Size l r n (Picard.damp a F) := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨B/a.p,div_pos hB ha.p_pos,?_⟩
  filter_upwards [hb] with d hd t ht z hz
  have h₁ := mul_nonneg hB.le (scale_pos d n).le
  have hr := rate_le ha d
  apply (duhamel_damped (ha.p_pos.trans_le hr) ht.1 h₁ (φ := fun s => F d s z)
    (fun s hs => hd s ⟨hs.1,hs.2.trans ht.2⟩ z hz)).trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left h₁ ha.p_pos hr

end Picard
end DelayedHopf
