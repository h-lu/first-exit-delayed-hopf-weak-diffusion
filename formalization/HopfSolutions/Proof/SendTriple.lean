module

public import HopfSolutions.Proof.SendPair

/-! The constant Fourier coefficient of the odd pair and the two even-mode errors. -/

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

lemma baseOdd_mul (z : ℂ) :
    Arc.mul (baseOdd z) (baseOdd z) = (6*z)⁻¹ • Arc.mul Arc.e Arc.e := by
  simp only [baseOdd,map_smul,smul_apply,smul_smul,← sq,inv_pow,half_sq]

lemma baseOdd_zero (z t : ℂ) :
    Arc.mul (Arc.mul (baseOdd z) (baseOdd z)) (pureMode t) 0 = t/(3*z) := by
  rw [baseOdd_mul,map_smul,smul_apply,Arc.smul_apply,Arc.times_e₂]
  norm_num [pureMode_apply]
  ring

lemma pair_norm (hb : 0 < B) (hz : 1 ≤ ‖z‖)
    (hp : ‖P - baseOdd z‖ ≤ oddError B ‖z‖)
    (hq : ‖Q - baseOdd z‖ ≤ oddError B ‖z‖) :
    ‖Arc.mul P Q‖ ≤ (2+B)^2/‖z‖ := by
  refine (Arc.mul_norm P Q).trans ((mul_le_mul (fullOdd hb hz hp) (fullOdd hb hz hq)
    (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [← sq,div_pow,Real.sq_sqrt (norm_nonneg _)]

def tripleCost (B D : ℝ) := (2+B)^2*B + pairCost B * D

lemma triple_error {W : Modes} (hb : 0 < B) (hz : 1 ≤ ‖z‖)
    (hp : ‖P - baseOdd z‖ ≤ oddError B ‖z‖)
    (hq : ‖Q - baseOdd z‖ ≤ oddError B ‖z‖)
    (hw : ‖W - pureMode t‖ ≤ B/‖z‖) (ht : ‖t‖ ≤ D) :
    ‖tripleMode P Q W 0 - t/(3*z)‖ ≤ tripleCost B D*(1+Real.log ‖z‖)/‖z‖^2 := by
  have hD := (norm_nonneg _).trans ht
  have hl := Real.log_nonneg hz
  have h₁ := pair_norm hb hz hp hq
  have h₂ := pair_error hb hz hp hq
  have h₃ : ‖pureMode t‖ ≤ D := (pureMode_norm _).trans_le ht
  let R := Arc.mul (baseOdd z) (baseOdd z)
  rw [← baseOdd_zero]
  refine le_trans (Arc.coord (Arc.mul (Arc.mul P Q) W - Arc.mul R (pureMode t)) 0) ?_
  calc
    _ ≤ ‖Arc.mul (Arc.mul P Q) (W-pureMode t)‖+
        ‖Arc.mul (Arc.mul P Q-R) (pureMode t)‖ := by
      rw [map_sub,map_sub,_root_.sub_apply]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖Arc.mul P Q‖ * ‖W-pureMode t‖ + ‖Arc.mul P Q-R‖ * ‖pureMode t‖ :=
        add_le_add (Arc.mul_norm ..) (Arc.mul_norm ..)
    _ ≤ (2+B)^2/‖z‖ * (B/‖z‖) + (pairCost B*(1+Real.log ‖z‖)/‖z‖^2)*D :=
      add_le_add (mul_le_mul h₁ hw (norm_nonneg _) (by positivity))
        (mul_le_mul h₂ h₃ (norm_nonneg _) ((norm_nonneg _).trans h₂))
    _ ≤ _ := by
      rw [tripleCost]
      have ht' := zero_lt_one.trans_le hz
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ (2+B)^2*B by positivity) hl]

end Emission
end DelayedHopf
