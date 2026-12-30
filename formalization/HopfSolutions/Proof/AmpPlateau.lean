module

public import HopfSolutions.Proof.AmpVariation

/-! The slow drift from the plateau on all physical intervals of length at most R divided by η. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Amplify

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}

def price (a : Data) (K : ℝ) := 1+a.p*a.H^2/4+15/(2*a.M)+|K|

lemma price_pos (ha : a.Valid) (K) : 0 < price a K := by
  have := ha.p_pos
  have := ha.M_pos
  unfold price
  positivity

lemma drift_bound (ha : a.Valid) (he : 0 < η) (he' : η ≤ 1)
    (hl : η*L η ∈ Icc (0:ℝ) 1) (hy : |y| ≤ K) :
    |slow a η y - plateau a η| ≤ price a K * η^2 := by
  have ht : slow a η y - plateau a η =
      (-a.p*a.H^2/4 + 15/(2*a.M)*(η*L η) + η*y)*η^2 := by
    unfold slow s₀ plateau
    ring
  rw [ht,abs_mul,abs_of_nonneg (sq_nonneg η)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_add_le ..) le_rfl).trans
  have hp := ha.p_pos
  have hm := ha.M_pos
  rw [neg_mul,neg_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ a.p*a.H^2/4),
    abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ 15/(2*a.M)) hl.1),
    abs_mul,abs_of_pos he]
  unfold price
  linarith only [mul_le_of_le_one_left (abs_nonneg y) he',hy,le_abs_self K,
    mul_le_of_le_one_right (by positivity : 0 ≤ 15/(2*a.M)) hl.2]

lemma forward (ha : a.Valid) (K R : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ b χ X, |tip a b η χ X| ≤ K → ∀ t ∈ Icc 0 (R/η),
      fromVertex a b η χ X t ∈ a.window ∧
        |fromVertex a b η χ X t - plateau a η| ≤ price a (K+R)*η^2 := by
  filter_upwards [eta_small,Initial.window_real ha (B := K+R)] with η he hw b χ X hk t ht
  have ht' : |tip a b η χ X + η*t| ≤ K+R := by
    apply (abs_add_le ..).trans
    rw [abs_of_nonneg (mul_nonneg he.1.le ht.1),mul_comm]
    exact add_le_add hk ((le_div_iff₀ he.1).mp ht.2)
  rw [show fromVertex a b η χ X t = slow a η (tip a b η χ X + η*t) by
    unfold fromVertex tip slow eps; ring]
  exact ⟨hw _ (ht'.trans (le_mul_of_one_le_right ((abs_nonneg _).trans ht') he.2.2.1)),
    drift_bound ha he.1 he.2.1 ⟨mul_nonneg he.1.le (zero_le_one.trans he.2.2.1),he.2.2.2⟩ ht'⟩

end Amplify
end DelayedHopf
