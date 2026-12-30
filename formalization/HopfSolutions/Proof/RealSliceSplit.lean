module

public import HopfSolutions.Proof.RealSliceModes

/-! Exact separation of the two carriers from even and odd errors at zero displacement. -/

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

variable {E : Packet}

lemma split_index (he : 0 < η) (m : ℕ) (J : Jet) (E : Packet) (n : ℤ) :
    J .direct n 0 =
      Fast.evenPart J .direct n 0 + (Real.sqrt η:ℂ)*
        (oddDifference m η J E .direct n 0 + main E n) := by
  rcases Int.even_or_odd n with hn|hn
  · have hv : |n| ≠ 1 := by
      have := Int.even_iff.mp hn
      rcases abs_choice n with h|h <;> omega
    simp [oddDifference,truncate,Fast.evenPart,hn,Int.not_odd_iff_even.mpr hn,main,hv]
  have hp := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr he).ne'
  simp [Fast.evenPart,Int.not_even_iff_odd.mpr hn,oddDifference,truncate,hn,main,
    mul_div_cancel₀ _ hp]

lemma split_center (he : 0 < η) (hr : 0 < r) (ho : JetBound m r C (oddDifference m η J E))
    (hv : Growth.Control m r freq (Fast.evenPart J) D) (a X) :
    ‖center a η X J - Real.sqrt η • pairSum a η X E‖ ≤ D + Real.sqrt η*C := by
  obtain ⟨h₁,hv'⟩ := center_estimate hr (hv .direct) a η X
  obtain ⟨h₂,ho'⟩ := center_estimate hr (Growth.control hr.le ho .direct) a η X
  have hs := h₁.add ((h₂.add (main_sum a η X E)).mul_left (Real.sqrt η:ℂ))
  have ht : center a η X J = center a η X (Fast.evenPart J) +
      (Real.sqrt η:ℂ)*(center a η X (oddDifference m η J E) + pairSum a η X E) := by
    refine HasSum.tsum_eq (hs.congr_fun (g := fun n =>
      Rebuild.phase (N a η) X 0 n * J .direct n 0) ?_)
    intro n
    rw [split_index he m J E n]
    ring
  rw [ht,Complex.real_smul,mul_add,← add_assoc,add_sub_cancel_right]
  refine (norm_add_le ..).trans (add_le_add hv' ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ho' (Real.sqrt_nonneg _)

end Emission.RealAxis
end DelayedHopf
