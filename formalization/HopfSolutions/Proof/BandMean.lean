module

public import HopfSolutions.Proof.BandBudget

/-! The angular mean and the cancellation of first-order terms in its cubic correction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

lemma conv_right {f g : ℤ → ℂ} (hg : ∀ j, j ≠ 0 → g j = 0) (n) :
    conv f g n = f n * g 0 := by
  have he := finite_conv (f := f) (g := g) (S := {0}) (fun j hj => hg j (by simpa using hj)) n
  simpa using he

lemma conv_left {f g : ℤ → ℂ} (hf : ∀ j, j ≠ 0 → f j = 0) (n) :
    conv f g n = f 0 * g n := by
  rw [conv,DiscreteConvolution.addRingConvolution_comm,← conv,conv_right hf,mul_comm]

lemma low_vanish (P i d) (n : ℤ) (hn : n ≠ 0) : line (low P) i d n = 0 := by
  simp [low,line,hn]

lemma low_cubic (P i) (hn : n ≠ 0) : cubic (low P) i n = 0 := by
  funext d
  rw [Tracks.cubic_eq]
  simp [Tracks.triple,conv_right (low_vanish _ _ _),low_vanish _ _ _ n hn]

lemma low_constant (P i) :
    cubic (low P) i 0 0 = P i 0 0 * P i 0 0 * P i.other 0 0 := by
  rw [Tracks.cubic_eq]
  simp [Tracks.triple,conv_right (low_vanish _ _ _)]
  rfl

lemma tangent_mean (P Q i) (d : ℕ) :
    Tracks.tangent (low P) Q i 0 d = Tracks.tangent (low P) (low Q) i 0 d := by
  have h (i j) : line (low Q) i j 0 = line Q i j 0 := by simp [line,low]
  have hh (i j k) : ∀ n, n ≠ 0 →
      conv (line (low P) i j) (line (low P) i k) n = 0 := by
    intro n hn
    rw [conv_right (low_vanish _ _ _),low_vanish _ _ _ _ hn,zero_mul]
  simp only [Tracks.tangent,Pi.add_apply,Tracks.triple,conv_right (low_vanish P _ _),
    conv_left (low_vanish P _ _),conv_left (hh _ _ _),h]

lemma tangent_cancel (P i) : Tracks.tangent (low P) (P - low P) i 0 = 0 := by
  funext d
  have hh : low (P - low P) = 0 := by
    funext i n
    by_cases hn : n = 0 <;> simp [low,hn]
  rw [tangent_mean,hh]
  simp [Tracks.tangent,Tracks.triple,line,Wiener.conv_fiber]

end Band
end DelayedHopf
