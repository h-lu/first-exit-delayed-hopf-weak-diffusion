module

public import HopfSolutions.Proof.PicardRotation

/-! Small exponential increments and their quadratic Taylor remainders. -/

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

def expF (F : Family) : Family := fun d t z => Complex.exp (F d t z)

def remainder (F : Family) := expF F-1-F

lemma Regular.exp (h : Regular l r F) : Regular l r (expF F) := by
  filter_upwards [h] with d hd
  exact ⟨fun _ ht _ hz => (hd.space _ ht _ hz).cexp,fun _ hz => (hd.time _ hz).cexp⟩

lemma Regular.rem (h : Regular l r F) : Regular l r (remainder F) :=
  (h.exp.sub (Regular.one ..)).sub h

lemma Size.increment (h : Size l r n F) (hl : Vanishes l) (hn : 0 < n) :
    Size l r n (expF F-1) := by
  have ht := h.small hl hn zero_lt_one
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [ht,hb] with d h₁ h₂ t h₃ z hz
  rw [mul_assoc]
  exact (Complex.norm_exp_sub_one_le (h₁ _ h₃ _ hz)).trans
    (mul_le_mul_of_nonneg_left (h₂ _ h₃ _ hz) zero_le_two)

lemma Size.exp (h : Size l r n F) (hl : Vanishes l) (hn : 0 < n) :
    Size l r 0 (expF F) := by
  simpa only [sub_add_cancel] using (h.increment hl hn).bounded.add (Size.one l r)

lemma Size.rem (h : Size l r n F) (hl : Vanishes l) (hn : 0 < n) :
    Size l r (n+n) (remainder F) := by
  have ht := h.small hl hn zero_lt_one
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨B^2,by positivity,?_⟩
  filter_upwards [ht,hb] with d h₁ h₂ t h₃ z hz
  rw [scale_add,← sq,← mul_pow]
  exact (Complex.norm_exp_sub_one_sub_id_le (h₁ _ h₃ _ hz)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (h₂ _ h₃ _ hz) 2)

end Picard
end DelayedHopf
