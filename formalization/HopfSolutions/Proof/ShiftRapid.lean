module

public import HopfSolutions.Proof.ShiftVertical

/-! Errors smaller than every fixed power of the scale. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Shift

open Tracks Spectral Passage Growth Dependence Recenter
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

variable {Y Z : ℝ → Jet} {T : ℝ} {π₀ : Channel → ℤ → ℂ}

def Rapid (f : ℝ → ℝ) := ∀ d : ℕ, ∀ᶠ η in 𝓝[>] (0:ℝ), f η ≤ η^d

namespace Rapid
variable {u v : ℝ → ℝ}

lemma mono (hu : Rapid u) (hv : ∀ᶠ η in 𝓝[>] (0:ℝ), v η ≤ u η) : Rapid v :=
  fun d => hv.mp ((hu d).mono fun _ hh hv' => hv'.trans hh)

lemma add (hu : Rapid u) (hv : Rapid v) : Rapid (fun η => u η + v η) := by
  intro d
  filter_upwards [hu (d+1),hv (d+1),eta_small,eta_tendsto.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))] with η h₁ h₂ he hh
  rw [pow_succ] at h₁ h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hh (pow_nonneg he.1.le d)]

lemma mul (hu : Rapid u) (hK : 0 ≤ K) : Rapid (fun η => K*u η) := by
  intro d
  have h : Tendsto (fun η : ℝ => K*η) (𝓝[>] 0) (𝓝 0) := by
    simpa using eta_tendsto.const_mul K
  filter_upwards [hu (d+1),eta_small,h.eventually (ge_mem_nhds zero_lt_one)] with η hh he hk
  apply (mul_le_mul_of_nonneg_left hh hK).trans
  rw [pow_succ,mul_left_comm]
  exact mul_le_of_le_one_right (pow_nonneg he.1.le _) hk

lemma div (hu : Rapid u) (j : ℕ) : Rapid (fun η => u η / η^j) := by
  intro d
  filter_upwards [hu (d+j),eta_small] with η hh he
  rwa [div_le_iff₀ (pow_pos he.1 _),← pow_add]

lemma exp (hb : 0 < B) : Rapid (fun η => Real.exp (-B/η)) := by
  intro d
  have h : Tendsto (fun η : ℝ => (d:ℝ)*(η*DelayedHopf.L η)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_eta_L.const_mul (d:ℝ)
  filter_upwards [eta_small,h.eventually (ge_mem_nhds hb)] with η he hh
  rw [← Real.le_log_iff_exp_le (pow_pos he.1 _),Real.log_pow,div_le_iff₀ he.1]
  rw [L_eq] at hh
  linarith only [hh]

lemma terminal (hb : 0 < B) : Rapid (fun η => Real.exp (-B*Fast.terminal η)) := by
  intro d
  filter_upwards [eta_small,tendsto_L.eventually (eventually_ge_atTop ((d:ℝ)/B))]
    with η he hl
  have h₁ := (div_le_iff₀ hb).mp hl
  rw [← Real.le_log_iff_exp_le (pow_pos he.1 _),Real.log_pow,Fast.terminal,
    ← neg_neg (Real.log η),← L_eq]
  linarith only [mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans he.2.2.1)]

lemma cut : Rapid (fun η => (1/2:ℝ)^(smallDegree η)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (terminal hl).mono
  filter_upwards with η
  have h : Fast.terminal η ≤ (smallDegree η:ℝ) := Nat.le_ceil _
  rw [one_div,inv_pow,← Real.exp_log (by positivity : 0 < (2:ℝ)^(smallDegree η)),
    Real.log_pow,← Real.exp_neg,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h hl.le]

lemma projection (ha : a.Valid) (hb : 1 < b.Cstar) (hk : 0 ≤ K) (hB : 0 < B) :
    Rapid (fun η => error a b η B K) := by
  have h := ((cut.mul (penalty_pos ha hb hk).le).div 4)
  apply (((exp hB).add ((exp hB).mul hk)).add h).mono
  filter_upwards with η
  exact le_of_eq (by unfold error tail; ring)
end Rapid

end Shift
end DelayedHopf
