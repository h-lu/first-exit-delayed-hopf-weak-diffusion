module

public import HopfSolutions.Proof.SendAcross

/-! Removal of the integrating factor and of the explicit rational correction. -/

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

lemma gauge_cancel (hz : z ≠ 0) (c : ℂ) :
    gauge z * (c*Complex.exp (-z)*z^(-2/3:ℂ)) = c := by
  rw [gauge,Complex.exp_neg,neg_div,Complex.cpow_neg]
  have he := Complex.exp_ne_zero z
  have hu := Complex.cpow_ne_zero_iff.mpr (Or.inl hz : z ≠ 0 ∨ (2/3:ℂ) = 0)
  field_simp

lemma split_gauge (hy : 1 ≤ y) (hD : 0 < D)
    (ht : ‖corrected a Y (vertical x y)-c‖ ≤ Real.exp x*D*primitive y) :
    ‖slowMode a Y (vertical x y) - c*Complex.exp (-vertical x y)*(vertical x y)^(-2/3:ℂ)‖ ≤
      (12*D+‖bias a Y‖)*(1+Real.log y)/y := by
  let z := vertical x y
  have hp := zero_lt_one.trans_le hy
  have hq : y ≤ ‖z‖ := vert_ge x y
  have hr := hp.trans_le hq
  have hne := norm_pos_iff.mp hr
  have hl := Real.log_nonneg hy
  have hnorm : ‖gauge z‖ = Real.exp x*‖z‖^(2/3:ℝ) := by rw [gauge_norm,vert_re]
  have hw : ‖slowMode a Y z+bias a Y/z-c*Complex.exp (-z)*z^(-2/3:ℂ)‖ ≤
      12*D*(1+Real.log y)/y := by
    apply le_of_mul_le_mul_left _ (show 0 < ‖gauge z‖ by rw [hnorm]; positivity)
    rw [← norm_mul,mul_sub,gauge_cancel hne]
    refine ht.trans ?_
    rw [hnorm]
    apply (mul_le_mul_of_nonneg_left (primitive_le hy)
      (show 0 ≤ Real.exp x*D by positivity)).trans
    have hs := Real.rpow_le_rpow hp.le hq (by norm_num : (0:ℝ) ≤ 2/3)
    calc
      _ = Real.exp x*y^(2/3:ℝ)*(12*D*(1+Real.log y)/y) := by
        field_simp
        rw [← Real.rpow_add hp]
        norm_num
      _ ≤ _ := by gcongr
  calc
    _ ≤ ‖slowMode a Y z+bias a Y/z-c*Complex.exp (-z)*z^(-2/3:ℂ)‖ + ‖bias a Y/z‖ := by
      rw [add_sub_right_comm]
      simpa only [sub_neg_eq_add,norm_neg] using
        norm_le_norm_sub_add (slowMode a Y z-c*Complex.exp (-z)*z^(-2/3:ℂ)) (-(bias a Y/z))
    _ ≤ 12*D*(1+Real.log y)/y + ‖bias a Y‖*(1+Real.log y)/y := by
      refine add_le_add hw ?_
      rw [norm_div]
      gcongr
      exact le_mul_of_one_le_right (norm_nonneg _) (by linarith)
    _ = _ := by ring

end Emission
end DelayedHopf
