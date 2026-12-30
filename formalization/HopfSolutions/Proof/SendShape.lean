module

public import HopfSolutions.Proof.SendBounds
public import HopfSolutions.Proof.SendSystem
public import HopfSolutions.Proof.ArcBasis

/-! Leading Fourier vectors and first errors in the Wiener norm. -/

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

def baseOdd (z : ℂ) : Modes := ((6*z)^(1/2:ℂ))⁻¹ • Arc.e
def pureMode (t : ℂ) : Modes := t • Arc.atom 0

lemma baseOdd_apply (z : ℂ) (n : ℤ) : baseOdd z n = firstOdd z n := by
  rw [baseOdd,Arc.smul_apply,Arc.e,Arc.twin_apply one_pos,firstOdd,fundamentals]
  exact (div_eq_inv_mul ..).symm

lemma pureMode_apply (t : ℂ) (n : ℤ) : pureMode t n = if n = 0 then t else 0 := by
  simp [pureMode,Arc.atom_apply]

lemma pureMode_norm (t : ℂ) : ‖pureMode t‖ = ‖t‖ := by
  rw [pureMode,norm_smul,Arc.atom_norm,mul_one]

lemma mass_of_moment (h : Moment P K) : ‖P‖ ≤ K := by
  rw [Arc.norm_eq]
  apply le_trans _ h.2
  exact (Arc.mass P).summable.tsum_le_tsum (fun n =>
    le_mul_of_one_le_left (norm_nonneg _) (by simp)) h.1

lemma baseOdd_norm (hz : 0 < ‖z‖) : ‖baseOdd z‖ ≤ 2/Real.sqrt ‖z‖ := by
  rw [baseOdd,norm_smul,Arc.e_norm,norm_inv,← div_eq_inv_mul,
    show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,Complex.norm_cpow_real,
    ← Real.sqrt_eq_rpow,norm_mul,Complex.norm_ofNat]
  exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hz)
    (Real.sqrt_le_sqrt (by linarith))

def oddError (B r : ℝ) := B*(1+Real.log r)/r^(3/2:ℝ)

structure Shape (a : Data) (Y : Inner) (B : ℝ) (z : ℂ) : Prop where
  pos : 0 < B
  large : 1 ≤ ‖z‖
  oddA : ‖Y.A z - baseOdd z‖ ≤ oddError B ‖z‖
  oddC : ‖Y.C z - baseOdd z‖ ≤ oddError B ‖z‖
  evenH : ‖Y.H z - pureMode (Y.H z 0)‖ ≤ B/‖z‖
  evenK : ‖Y.K z - pureMode (Y.input a .reflected)‖ ≤ B/‖z‖
  central : ‖Y.H z 0 - Y.input a .direct‖ ≤ B/‖z‖^(2/3:ℝ)
  incoming : z.im ≤ 0 → ‖Y.H z 0 - Y.input a .direct‖ ≤ B*(1+Real.log ‖z‖)/‖z‖

lemma shapes (hu : 1 < b.Kstar) (h : InnerBounds a b Y) :
    ∃ B > (0:ℝ), ∀ z ∈ half b, Shape a Y B z := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B,hB,fun z hz => ?_⟩
  obtain ⟨ha,hc,hh,hk,ht,hi⟩ := h z hz
  refine ⟨hB,hu.le.trans (le_trans hz (Complex.re_le_norm z)),mass_of_moment ?_,mass_of_moment ?_,
    mass_of_moment ?_,mass_of_moment ?_,ht,hi⟩
  · convert ha using 1
    funext n
    rw [Arc.sub_apply,baseOdd_apply]
    rfl
  · convert hc using 1
    funext n
    rw [Arc.sub_apply,baseOdd_apply]
    rfl
  · convert hh using 1
    funext n
    rw [Arc.sub_apply,pureMode_apply]
    split <;> simp_all only [sub_self,sub_zero]
  · convert hk using 1
    funext n
    rw [Arc.sub_apply,pureMode_apply]

end Emission
end DelayedHopf
