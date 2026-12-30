module

public import HopfSolutions.Proof.GrowthProduct

/-! The full first variation is bounded uniformly under angular weight truncation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Growth

open Tracks Passage Spectral

variable {x y t s r a' b' c A B C D L M : ℝ} {I : Set ℝ} {f g ρ : ℝ → ℝ}
variable {u : ℝ → ℂ} {z v w : ℂ} {m k d : ℕ} {i : Channel} {n : ℤ}
variable {p q j : ℤ → ℝ} {F G H : ℕ → ℤ → ℂ} {u₀ v₀ w₀ : Jet}
open Wiener

def cap (L : ℝ) (n : ℤ) := min L (freq n)

lemma cap_one (hL : 1 ≤ L) (n : ℤ) : 1 ≤ cap L n := le_min hL (freq_one n)
lemma cap_le (L : ℝ) (n : ℤ) : cap L n ≤ freq n := min_le_right ..

lemma cap_first (hL : 1 ≤ L) (n j : ℤ) : cap L (n+j) ≤ cap L n * freq j := by
  by_cases hn : L ≤ freq n
  · rw [show cap L n = L from min_eq_left hn]
    exact (min_le_left ..).trans (le_mul_of_one_le_right (zero_le_one.trans hL) (freq_one _))
  rw [show cap L n = freq n from min_eq_right (le_of_not_ge hn)]
  exact (cap_le ..).trans (freq_mul ..)

lemma cap_second (hL : 1 ≤ L) (n j : ℤ) : cap L (n+j) ≤ freq n * cap L j := by
  rw [add_comm,mul_comm]; exact cap_first hL j n

def Control (m : ℕ) (r : ℝ) (p : ℤ → ℝ) (u : Jet) (A : ℝ) :=
  ∀ i, Bounded m r p (line u i) A

lemma jet_eq (m : ℕ) (r : ℝ) (u : Jet) (n : ℤ) :
    jetMass m r u n = freq n*pnorm m r (u .direct n) + freq n*pnorm m r (u .reflected n) := by
  simp only [jetMass,pnorm,freq,add_mul,Finset.sum_add_distrib,mul_add]

lemma control (hr : 0 ≤ r) (hu : JetBound m r A u₀) : Control m r freq u₀ A := by
  intro i S
  apply le_trans _ (finite_of hr hu S)
  apply Finset.sum_le_sum
  intro n _
  rw [jet_eq]
  cases i with
  | direct => exact le_add_of_nonneg_right (mul_nonneg (freq_pos _).le (pnorm_nn hr _ _))
  | reflected => exact le_add_of_nonneg_left (mul_nonneg (freq_pos _).le (pnorm_nn hr _ _))

lemma line_triple (hu : Lines u₀) (hv : Lines v₀) (hw : Lines w₀) (i : Channel) :
    line (Tracks.triple u₀ v₀ w₀) i =
      product (line u₀ i) (product (line v₀ i) (line w₀ i.other)) := by
  funext d n
  rw [← triple_eq (hu i) (hv i) (hw i.other)]
  simp only [line,Tracks.triple,Spectral.triple,Finset.sum_apply]

lemma tangent_est (hu : Lines u₀) (hv : Lines v₀) (hr : 0 < r)
    (hL : 1 ≤ L) (hA : Control m r freq u₀ A) (hB : Control m r (cap L) v₀ B) :
    Control m r (cap L) (tangent u₀ v₀) (3*A^2*B) := by
  intro i
  have hh := cap_one hL
  have h₁ := (hA i).product (hA i.other) hr freq_one freq_one freq_one freq_mul
  have h₂ := (hB i).product (hA i.other) hr hh freq_one hh (cap_first hL)
  have h₃ := (hA i).product (hB i.other) hr freq_one hh hh (cap_second hL)
  have ha := (hB i).product h₁ hr hh freq_one hh (cap_first hL)
  have hb := (hA i).product h₂ hr freq_one hh hh (cap_second hL)
  have hc := (hA i).product h₃ hr freq_one hh hh (cap_second hL)
  change Bounded _ _ _ (line (Tracks.triple v₀ u₀ u₀) i +
    line (Tracks.triple u₀ v₀ u₀) i + line (Tracks.triple u₀ u₀ v₀) i) _
  rw [line_triple hv hu hu,line_triple hu hv hu,line_triple hu hu hv]
  exact ((ha.add hb hr.le hh).add hc hr.le hh).le (le_of_eq (by ring))

lemma cubic_est (hu : Lines u₀) (hr : 0 < r) (hA : Control m r freq u₀ A) :
    Control m r freq (cubic u₀) (A^3) := by
  intro i
  rw [Tracks.cubic_eq,line_triple hu hu hu]
  have ht := (hA i).product (hA i.other) hr freq_one freq_one freq_one freq_mul
  exact ((hA i).product ht hr freq_one freq_one freq_one freq_mul).le (le_of_eq (by ring))

end Growth
end DelayedHopf
