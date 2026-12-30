module

public import HopfSolutions.Proof.PatchResidual
public import HopfSolutions.Proof.BandTail

/-! Finite synthesis and an explicit first moment estimate for angular truncation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Patch

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

open Rebuild
variable {Z R₀ ξ₀ h h₀ g₀ C C₀ C₁ B₁ K₁ : ℝ} {N₀ : ℤ}
variable {F₁ F₂ : ℕ → ℤ → ℂ} {p₁ p₂ : ℤ → ℂ}

def partialSum (S : Finset ℤ) (m : ℕ) (N₀ : ℤ) (X : Space) (P : Jet) (Z : ℝ) :=
  ∑ n ∈ S, item m N₀ X Z (line P .direct) n

def draw (m : ℕ) (N₀ : ℤ) (X : Space) (P : Jet) (Z : ℝ) :=
  value m N₀ X Z (line P .direct)

lemma moments_kept (hk : Kept S m P) (i k) : moments k (line P i) := by
  intro d
  apply summable_of_ne_finset_zero (s := S)
  intro n hn
  simp [line,hk.2 i n hn]

lemma finite (hk : Kept S m P) (N₀ X Z) :
    draw m N₀ X P Z = partialSum S m N₀ X P Z := by
  have hh := item_sum (m := m) (fun d _ => (moments_kept hk .direct 2).sum d) N₀ X Z
  apply hh.unique
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  simp [item,line,hk.2 .direct n hn,eval]

lemma draw_bound (hr : 0 < r) (hz : |Z| ≤ r) (hp : Budget m r A P) (N₀ X) :
    ‖draw m N₀ X P Z‖ ≤ A := value_le (hp.bound _) hr hz _ _

lemma item_le (hz : |Z| ≤ r) (m N₀ X P n) :
    ‖item m N₀ X Z (line P .direct) n‖ ≤ pnorm m r (P .direct n) := by
  rw [item,norm_mul,phase_norm,one_mul]
  exact eval_le hz _ _

lemma outside_error (hz : |Z| ≤ r)
    (hs : CoversRange S R) (hR : 0 < R) (hp : ∀ d, d ≤ m → Summable (line P .direct d))
    (hf : Bounded m r freq (line Q .direct) A)
    (hh : ∀ n, n ∉ S → P .direct n = Q .direct n) (N₀ X) :
    ‖draw m N₀ X P Z - partialSum S m N₀ X P Z‖ ≤ A/R := by
  have hv := item_sum (m := m) (F := line P .direct) hp N₀ X Z
  apply le_of_tendsto (hv.sub_const (partialSum S m N₀ X P Z)).norm
  filter_upwards [eventually_ge_atTop S] with L hl
  rw [partialSum,← Finset.sum_sdiff_eq_sub hl,le_div_iff₀ hR,mul_comm]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) hR.le).trans
  rw [Finset.mul_sum]
  apply le_trans _ (hf (L \ S))
  apply Finset.sum_le_sum
  intro n hn
  have hn' := (Finset.mem_sdiff.mp hn).2
  exact mul_le_mul (hs.outside _ hn') ((item_le hz m N₀ X P n).trans_eq
    (by rw [hh n hn']; rfl)) (norm_nonneg _) (freq_pos n).le

lemma truncate_error (hr : 0 < r) (hz : |Z| ≤ r)
    (hs : CoversRange S R) (hR : 0 < R)
    (hf : Bounded m r freq (line P .direct) A) (N₀ X) :
    ‖draw m N₀ X P Z - partialSum S m N₀ X P Z‖ ≤ A/R := by
  exact outside_error hz hs hR (fun _ hd => hf.summed hr freq_one hd) hf (fun _ _ => rfl) N₀ X

end Patch
end DelayedHopf
