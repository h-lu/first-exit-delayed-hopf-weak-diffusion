module

public import HopfSolutions.Proof.SpectralJets

/-! Cauchy–Riemann defect at the nonlinear initial section, uniform in both fields and every retained degree. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spectral

open Tracks Cells Wiener

variable {a : Data} {η r s t b A B C D R L : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j n : ℤ} {m k d : ℕ} {w z : ℂ} {F : Trace}
variable {χ χ₀ : ℝ} {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}

def aliasConst (a : Data) (χ₀ A r : ℝ) :=
  2*(1+χ₀)*cubicConst A r + sourceBound a

def initialError (a : Data) (η χ₀ A B r : ℝ) (m : ℕ) :=
  endsBound a r B * (1/2)^m + aliasConst a χ₀ A r * leak a η r

structure AtPoint (a : Data) (η r A B : ℝ) (X : Space) (F : Trace) (z : ℂ) : Prop where
  envelope : Envelope a η r A (F z)
  upper : 0 ≤ B
  tail : EndBound a η r B X (F z)

lemma mismatch_direct (ha : a.Valid) (hn : 0 < N a η) (hh : Late.normal a η)
    (he : η ∈ Ioc 0 1) (hr : r ∈ Ioc 0 a.σ) (hχ : |χ| ≤ χ₀)
    (hf : AtPoint a η r A B X F z) (hg : Envelope a η r A (F (conj z)))
    (hd : d ≤ m) :
    Estimate ((r/16)^d) (line (mismatch a η χ X m F z) .direct d)
      (initialError a η χ₀ A B r m) := by
  have hp := hr.1
  have h₁ := end_error ha hn hh hf.tail hp hf.upper m d
  have h₂ : Estimate ((r/8)^d) (nlError a η X F z d) (cubicConst A r*leak a η r) :=
    triple_error hf.envelope (mirror_env hn hp hg) hn hp X d
  have h₃ := source_error ha hr hn X d
  have hβ := Iteration.beta_range hχ
  have hu : ‖(η:ℂ)^2‖ ≤ 1 := by
    rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg he.1.le]
    exact pow_le_one₀ he.1.le he.2
  have ht := (h₂.smul (-beta χ)).add (h₃.smul ((η:ℂ)^2)) (by positivity)
  rw [separate ha he.1 hd,initialError,aliasConst,add_mul]
  apply h₁.add _ (by positivity)
  exact (ht.reduce (pow_le_pow_left₀ (by positivity) (by linarith) _)).le
    (add_le_add ((mul_le_mul_of_nonneg_right hβ h₂.nonneg).trans_eq (mul_assoc ..).symm)
      (mul_le_of_le_one_left h₃.nonneg hu))

lemma mismatch_bound (ha : a.Valid) (hn : 0 < N a η) (hh : Late.normal a η)
    (he : η ∈ Ioc 0 1) (hr : r ∈ Ioc 0 a.σ) (hχ : |χ| ≤ χ₀)
    (hf : AtPoint a η r A B X F z) (hg : AtPoint a η r A B X F (conj z))
    (hd : d ≤ m) (i : Channel) :
    Estimate ((r/16)^d) (line (mismatch a η χ X m F z) i d)
      (initialError a η χ₀ A B r m) := by
  cases i with
  | direct => exact mismatch_direct ha hn hh he hr hχ hf hg.envelope hd
  | reflected =>
    rw [reflection]
    exact mirror_est (mismatch_direct ha hn hh he hr hχ hg
      (by simpa only [starRingEnd_self_apply] using hf.envelope) hd)

theorem defect_wall (ha : a.Valid) (hn : 0 < N a η) (hh : Late.normal a η)
    (he : η ∈ Ioc 0 1) (hr : r ∈ Ioc 0 a.σ) (hχ : |χ| ≤ χ₀)
    (hf : AtPoint a η r A B X F z) (hg : AtPoint a η r A B X F (conj z))
    (hc : Candidate a η χ X m x y D L F U V) (hz : z ∈ wall a x y)
    (hs : s ∈ Icc 0 (r/32)) :
    JetBound m s (8/η * initialError a η χ₀ A B r m)
      (defect a (params a η χ X m) U V z) := by
  rw [show 8/η * initialError a η χ₀ A B r m =
    4*(2/η * initialError a η χ₀ A B r m) by ring]
  apply halve_radius hs.1 (s := r/16) (by linarith [hs.2]) (hc.short hz.1)
  intro i d hd
  have h₀ := hr.1
  have hη := he.1
  apply (mismatch_bound ha hn hh he hr hχ hf hg hd i).mult (by positivity) (by positivity)
  intro n
  rw [line,hc.start hz hη hd,line,mismatch,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,
    Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,show entry a η X m (Section.flow a η χ F) z i n d =
      initialJet a η (Section.flow a η χ F) z X i n d from ite_eq_left hd,
    norm_mul,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hη.le]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    ((Passage.velocity_slope ha i n).bound ha) hη.le) (norm_nonneg _)

end Spectral
end DelayedHopf
