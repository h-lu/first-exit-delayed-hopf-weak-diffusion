module

public import HopfSolutions.Proof.ArcCandidate

/-! Uniqueness on [0,1] without any symmetry assumption on candidate solutions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w : ℂ} {A B C E : Spectrum} {K D L : ℝ}

lemma Near.mono (h : Near K D A B) (hd : D ≤ L) : Near K L A B := by
  intro x hx
  exact (h x hx).trans (mul_le_mul_of_nonneg_right hd (weight_nn K hx.1))

lemma Near.unique (h : ∀ n : ℕ, Near K (0.98^n*D) A B) : EqOn A B (Icc 0 1) := by
  intro x hx
  have hl : Tendsto (fun n : ℕ => (0.98:ℝ)^n*D*weight K x) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 0.98) (by norm_num)).mul_const D).mul_const (weight K x)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto hl (Eventually.of_forall (fun n => h n x hx))))

lemma odd_unique (hw : ‖w‖ = 1) (h : OddSystem w A C) (k : OddSystem w B E) :
    EqOn A B (Icc 0 1) ∧ EqOn C E (Icc 0 1) := by
  obtain ⟨ha,hc⟩ := candidates h
  obtain ⟨hb,he⟩ := candidates k
  obtain ⟨a,ha₀,ha₁⟩ := ha.growth
  obtain ⟨b,hb₀,hb₁⟩ := hb.growth
  obtain ⟨c,hc₀,hc₁⟩ := hc.growth
  obtain ⟨e,he₀,he₁⟩ := he.growth
  let L := a+b+c+e
  have hL : 0 ≤ L := by unfold L; positivity
  have ga := ha₁.mono (show a ≤ L by unfold L; linarith)
  have gb := hb₁.mono (show b ≤ L by unfold L; linarith)
  have gc := hc₁.mono (show c ≤ L by unfold L; linarith)
  have ge := he₁.mono (show e ≤ L by unfold L; linarith)
  obtain ⟨d,_,hd⟩ := ha.near hb hL
  obtain ⟨f,_,hf⟩ := hc.near he hL
  have hu (n : ℕ) : Near L (0.98^n*max d f) A B ∧ Near L (0.98^n*max d f) C E := by
    induction n with
    | zero =>
      rw [pow_zero,one_mul]
      exact ⟨hd.mono (le_max_left ..),hf.mono (le_max_right ..)⟩
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact ⟨ha.improve hb hw ga gb gc ih.1 ih.2,hc.improve he hw gc ge ga ih.2 ih.1⟩
  exact ⟨Near.unique fun n => (hu n).1,Near.unique fun n => (hu n).2⟩

end Arc
end DelayedHopf
