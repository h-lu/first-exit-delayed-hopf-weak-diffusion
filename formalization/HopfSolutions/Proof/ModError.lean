module

public import HopfSolutions.Proof.ModEnds

/-! Exponential mismatch bounds before propagation along tilted characteristics. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Modulated

open Tracks Cells Wiener Spectral
variable {a : Data} {η r s b A B C D R L χ χ₀ K : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j l n : ℤ} {m k d : ℕ} {w z t e : ℂ} {F : Trace}
variable {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}
lemma mismatch_direct (ha : a.Valid) (hn : 0 < N a η) (hh : Late.normal a η)
    (he : η ∈ Ioc 0 1) (hr : r ∈ Ioc 0 a.σ) (hχ : |χ| ≤ χ₀)
    (hz : ‖z‖ ≤ r/8) (hf : Envelope a η (2*r) A (F t)) (hg : Envelope a η (2*r) A (F (conj t)))
    (hd : d ≤ m) :
    Estimate ((r/16)^d) (line (difference a η χ X z m F t) .direct d)
      (initialError a η χ₀ A (A*Initial.mass r) r m) := by
  have hp := hr.1
  have hzr : ‖z‖ ≤ r := by linarith
  have h₁ := end_error ha hn hh (envelope_end (twist_env hf hzr) hp X) hp
    (mul_nonneg hf.pos (Initial.mass_pos hp).le) m d
  have h₂ : Estimate ((r/8)^d) (nonlinear a η X z F t d) (cubicConst A r*leak a η r) :=
    Modulated.triple_error hf (mirror_env hn (by positivity) hg) hzr hn hp X d
  have h₃ := Modulated.source_error ha hr hn hz X d
  have hβ := Iteration.beta_range hχ
  have hu : ‖(η:ℂ)^2‖ ≤ 1 := by
    rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg he.1.le]
    exact pow_le_one₀ he.1.le he.2
  have ht := (h₂.smul (-beta χ)).add (h₃.smul ((η:ℂ)^2)) (by positivity)
  rw [Modulated.separate ha hn he.1 hd,initialError,aliasConst,add_mul]
  apply h₁.add _ (by positivity)
  exact (ht.reduce (pow_le_pow_left₀ (by positivity) (by linarith) _)).le
    (add_le_add ((mul_le_mul_of_nonneg_right hβ h₂.nonneg).trans_eq (mul_assoc ..).symm)
      (mul_le_of_le_one_left h₃.nonneg hu))

lemma mismatch_bound (ha : a.Valid) (hn : 0 < N a η) (hh : Late.normal a η)
    (he : η ∈ Ioc 0 1) (hr : r ∈ Ioc 0 a.σ) (hχ : |χ| ≤ χ₀)
    (hz : ‖z‖ ≤ r/8) (hf : Envelope a η (2*r) A (F t)) (hg : Envelope a η (2*r) A (F (conj t)))
    (hd : d ≤ m) (i : Channel) :
    Estimate ((r/16)^d) (line (difference a η χ X z m F t) i d)
      (initialError a η χ₀ A (A*Initial.mass r) r m) := by
  cases i with
  | direct => exact Modulated.mismatch_direct ha hn hh he hr hχ hz hf hg hd
  | reflected =>
    rw [Modulated.reflection]
    exact mirror_est (Modulated.mismatch_direct ha hn hh he hr hχ (by simpa) hg
      (by simpa only [starRingEnd_self_apply] using hf) hd)

end Modulated
end DelayedHopf
