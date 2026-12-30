module

public import HopfSolutions.Proof.RealSliceCarriers

/-! The two real fundamental modes and the constant coefficient of the reconstruction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission.RealAxis

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {t₀ Z : ℝ}

abbrev Packet := Channel → Side → ℕ → ℂ

def pairSum (a : Data) (η : ℝ) (X : Space) (P : Packet) :=
  fourier (N a η) X * P .direct .plus 0 + fourier (-N a η) X * P .direct .minus 0

def main (P : Packet) (n : ℤ) :=
  if |n| = 1 then P .direct (signAt .direct n) 0 else 0

lemma main_sum (a : Data) (η : ℝ) (X : Space) (P : Packet) :
    HasSum (fun n => Rebuild.phase (N a η) X 0 n * main P n) (pairSum a η X P) := by
  have h : ∀ n ∉ ({1,-1} : Finset ℤ), Rebuild.phase (N a η) X 0 n * main P n = 0 := by
    intro n hn
    have he : |n| ≠ 1 := by simp at hn; rcases abs_choice n with h|h <;> omega
    simp [main,he]
  convert hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) h using 1
  norm_num [pairSum,main,Rebuild.phase,signAt]

def center (a : Data) (η : ℝ) (X : Space) (J : Jet) :=
  Rebuild.synth (N a η) X 0 (line J .direct 0)

lemma center_eq (m a η X J) :
    Rebuild.value m (N a η) X 0 (line J .direct) = center a η X J := by
  simp [Rebuild.value,Rebuild.eval,Finset.sum_range_succ',center]

lemma center_estimate (hr : 0 < r) (h : Bounded m r freq (line J .direct) K) (a η X) :
    HasSum (fun n => Rebuild.phase (N a η) X 0 n * J .direct n 0) (center a η X J) ∧
    ‖center a η X J‖ ≤ K := by
  refine ⟨Rebuild.synth_sum (h.summed hr freq_one (Nat.zero_le _)) _ _ _,?_⟩
  rw [← center_eq m]
  exact Rebuild.value_le h hr (by simpa using hr.le) _ _

end Emission.RealAxis
end DelayedHopf
