module

public import HopfSolutions.Proof.SendNominal

/-! The first angular moment of the two signed principal terms and of the projected remainder. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample} {ζ : ι → ℂ} {q : Bool}

lemma normalized (h : o.Valid a b) (hf : Estimate 1 f K) (q i) :
    Estimate 1 (fun n => f n / rotate a o.r o.t q i n) (K/unit a q i) := by
  have hm := h.2.2.2.2
  intro T
  rw [le_div_iff₀ (unit_pos ..),Finset.sum_mul]
  apply le_trans _ (hf T)
  apply Finset.sum_le_sum
  intro n _
  rw [norm_div,rotate_abs hm.1 hm.2.1,mul_one,mul_one,mul_assoc,div_mul_cancel₀ _ (unit_pos ..).ne']

lemma estimate_jet (hw : 0 < w) (h : JetBound m w K J) (i : Channel) :
    Estimate 1 (fun n => J i n 0) K :=
  moment_mass ⟨Rebuild.jet_lines h hw,control hw.le h⟩ hw.le _

lemma pair_est {K : ℝ} (hf : ∀ n, |n| ≠ 1 → f n = 0)
    (hg : ∀ n, |n| = 1 → ‖f n‖ ≤ K) : Estimate 1 f (4*K) := by
  have hh := (spike_est 1 (f 1) zero_le_one).add (spike_est (-1) (f (-1)) zero_le_one) zero_le_one
  have he : (⇑(Spectral.spike 1 (f 1)) + ⇑(Spectral.spike (-1) (f (-1)))) = f := by
    funext n
    by_cases h₁ : n = 1
    · subst n; simp [spike_at]
    by_cases h₂ : n = -1
    · subst n; simp [spike_at]
    have h₃ : |n| ≠ 1 := by rw [Ne,abs_eq (by decide : (0:ℤ) ≤ 1)]; tauto
    simp [spike_at,h₁,h₂,hf n h₃]
  rw [he] at hh
  apply hh.le
  norm_num [freq]
  linarith [hg 1 (by decide),hg (-1) (by decide)]

abbrev Coefficients := Channel → Side → ℕ → ℂ

def model0 (η : ℝ) (P : Coefficients) (i : Channel) (n : ℤ) :=
  if |n| = 1 then (Real.sqrt η:ℂ)*P i (signAt i n) 0 else 0

lemma residual (he : 0 < η) (hw : 0 < w) {P : Coefficients}
    (h : JetBound m w K (oddDifference m η J P)) (i : Channel) :
    Estimate 1 (fun n => raw η true J i n 0 - model0 η P i n) (Real.sqrt η*K) := by
  have hs := (estimate_jet hw h i).smul (Real.sqrt η:ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hs
  apply hs.mono
  intro n
  have hh := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr he).ne'
  apply le_of_eq
  congr 2
  simp only [raw,weight,accepts,ite_true,div_one,model0,oddDifference,truncate,
    Nat.zero_le,Pi.smul_apply,smul_eq_mul]
  by_cases hn : Odd n
  · rw [ite_eq_left hn,ite_eq_left hn,mul_sub,mul_div_cancel₀ _ hh]
    split <;> simp
  have hn' : |n| ≠ 1 := by
    intro he
    rcases lane_cases he i with h|h <;> apply hn <;> rw [h] <;> apply lane_odd
  simp [hn,hn']

end Emission
end DelayedHopf
