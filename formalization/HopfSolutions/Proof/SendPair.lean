module

public import HopfSolutions.Proof.SendShape

/-! Wiener norm bound on the error in a pair of leading odd factors. -/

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

lemma threeHalves (hr : 0 < r) : r^(3/2:ℝ) = r * Real.sqrt r := by
  rw [Real.sqrt_eq_rpow,show (3/2:ℝ) = 1/2+1 by norm_num, Real.rpow_add_one hr.ne',mul_comm]

lemma oddError_le (hb : 0 < B) (hr : 1 ≤ r) :
    oddError B r ≤ B/Real.sqrt r := by
  have hp := zero_lt_one.trans_le hr
  rw [oddError,threeHalves hp,← div_div]
  gcongr
  exact (div_le_iff₀ hp).mpr (by nlinarith [Real.log_le_sub_one_of_pos hp])

lemma fullOdd (hb : 0 < B) (hz : 1 ≤ ‖z‖)
    (h : ‖P - baseOdd z‖ ≤ oddError B ‖z‖) :
    ‖P‖ ≤ (2+B)/Real.sqrt ‖z‖ := calc
  _ ≤ ‖P-baseOdd z‖+‖baseOdd z‖ := norm_le_norm_sub_add _ _
  _ ≤ B/Real.sqrt ‖z‖ + 2/Real.sqrt ‖z‖ :=
    add_le_add (h.trans (oddError_le hb hz)) (baseOdd_norm (zero_lt_one.trans_le hz))
  _ = _ := by ring

def pairCost (B : ℝ) := B*(4+B)

lemma pair_error (hb : 0 < B) (hz : 1 ≤ ‖z‖)
    (hp : ‖P - baseOdd z‖ ≤ oddError B ‖z‖)
    (hq : ‖Q - baseOdd z‖ ≤ oddError B ‖z‖) :
    ‖Arc.mul P Q - Arc.mul (baseOdd z) (baseOdd z)‖ ≤
      pairCost B*(1+Real.log ‖z‖)/‖z‖^2 := by
  have ht := zero_lt_one.trans_le hz
  have hu := Real.sqrt_pos.mpr ht
  have hw := Real.log_nonneg hz
  have h₁ := fullOdd hb hz hp
  have h₂ := baseOdd_norm ht
  calc
    _ ≤ ‖Arc.mul P (Q-baseOdd z)‖+‖Arc.mul (P-baseOdd z) (baseOdd z)‖ := by
      rw [map_sub,map_sub,_root_.sub_apply]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖P‖ * ‖Q-baseOdd z‖+‖P-baseOdd z‖ * ‖baseOdd z‖ :=
      add_le_add (Arc.mul_norm ..) (Arc.mul_norm ..)
    _ ≤ (2+B)/Real.sqrt ‖z‖ * oddError B ‖z‖ +
        oddError B ‖z‖ * (2/Real.sqrt ‖z‖) := by gcongr; exact (norm_nonneg _).trans hp
    _ = _ := by
      rw [oddError,threeHalves ht,pairCost]
      field_simp
      rw [Real.sq_sqrt ht.le]
      ring

end Emission
end DelayedHopf
