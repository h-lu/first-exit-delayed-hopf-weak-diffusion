module

public import HopfSolutions.Proof.PicardExponential

/-! Difference estimates for the exponential and the nonlinear remainder. -/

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

lemma Size.rem_mix (h : Size l r n F) (h' : Size l r m F) (hl : Vanishes l) (hn : 0 < n) :
    Size l r (n+m) (remainder F) := by
  have ht := h.small hl hn zero_lt_one
  obtain ⟨B,hB,hb⟩ := h
  obtain ⟨C,hC,hc⟩ := h'
  refine ⟨B*C,by positivity,?_⟩
  filter_upwards [ht,hb,hc] with d h₁ h₂ h₄ t h₃ z hz
  rw [scale_add,mul_mul_mul_comm]
  have he := Complex.norm_exp_sub_one_sub_id_le (h₁ _ h₃ _ hz)
  rw [sq] at he
  exact he.trans (mul_le_mul (h₂ _ h₃ _ hz) (h₄ _ h₃ _ hz) (norm_nonneg _)
    (mul_nonneg hB.le (scale_pos d n).le))

lemma exp_change (F G : Family) : expF F-expF G = (expF (F-G)-1)*expF G := by
  funext d t z
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.one_apply,expF,sub_mul,one_mul,
    ← Complex.exp_add,sub_add_cancel]

lemma rem_change (F G : Family) :
    remainder F-remainder G = (expF (F-G)-1)*(expF G-1)+remainder (F-G) := by
  unfold remainder
  linear_combination exp_change F G

lemma Size.exp_sub (h : Size l r n (F-G)) (hg : Size l r m G)
    (hl : Vanishes l) (hn : 0 < n) (hm : 0 < m) :
    Size l r n (expF F-expF G) := by
  rw [exp_change]
  exact (h.increment hl hn).right (hg.exp hl hm)

lemma Size.rem_sub (h : Size l r n (F-G)) (hf : Size l r m F) (hg : Size l r m G)
    (hl : Vanishes l) (hn : 0 < n) (hm : 0 < m) :
    Size l r (n+m) (remainder F-remainder G) := by
  rw [rem_change]
  exact ((h.increment hl hn).mul (hg.increment hl hm)).add (h.rem_mix (hf.sub hg) hl hn)

end Picard
end DelayedHopf
