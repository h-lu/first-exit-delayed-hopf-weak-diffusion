module

public import HopfSolutions.Proof.ReconRows

/-! Time derivatives of the slice on the real interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Rebuild

open Growth Tracks Passage Spectral Wiener Cells

variable {a : Data} {b : Setup} {η χ r R Z x y t s A B C D K : ℝ}
variable {m d k : ℕ} {i : Channel} {n j : ℤ} {X : Space} {P Q : ℕ → ℂ}
variable {p q : ℤ → ℂ} {u v : Jet} {J W : ℂ → Jet} {z w : ℂ}
variable {N₀ : ℤ} {F G H : ℕ → ℤ → ℂ}
variable {c : Coeff} {χ₀ : ℝ} {T : Frame} {G₀ : Trace}
variable {w₀ Y H₀ L₀ : ℝ} {u₀ : Trajectory} {A₀ : Waves} {P₀ : DiskFlow.Pair}
variable {D₀ r₀ : ℝ}

variable (h : Slice a b η χ χ₀ B X T G₀ J W T.right)
include h


lemma real_small (hs : s ∈ Icc (slow a η T.left) (slow a η T.right)) :
    b.Rstar*η ≤ T.rad b η (clock a η s) ∧
    JetBound (bigDegree b η) (T.rad b η (clock a η s)) 1 (J (clock a η s)) := by
  have ht := clock_maps a h.room.ep T.left T.right hs
  exact ⟨rad_lower T h.room.Rpos h.room.ep h.room.spare ht.2,
    h.small _ ⟨axis h.room.valid ht,ht.2⟩⟩

lemma real_slope (hz : b.Rstar*η/2 ≤ 1) :
    ∃ A : ℝ, ∀ s ∈ Icc (slow a η T.left) (slow a η T.right),
      Continuous (interpD a b η χ X J W s) ∧
      ∀ x ∈ Icc (-(b.Rstar*η/2)) (b.Rstar*η/2), ‖interpD a b η χ X J W s x‖ ≤ A := by
  have hr := h.solved.2.1
  rw [slab_full] at hr
  obtain ⟨_,_,hq⟩ := h.sol.size
  obtain ⟨C,hb⟩ := realD_uniform hq hr h.sol.decay
  refine ⟨‖1/η^3‖ * (((bigDegree b η:ℝ)+1)*(C*totalMass)),fun s hs => ?_⟩
  have hv := hb _ (clock_maps a h.room.ep T.left T.right hs)
  refine ⟨(value_cont hv (bigDegree b η) (N a η) X .direct).const_smul (1/η^3:ℝ),fun x hx => ?_⟩
  rw [interpD,norm_smul]
  exact mul_le_mul_of_nonneg_left (value_finite hv ((abs_le.mpr hx).trans hz) _ _ _ _) (norm_nonneg _)

lemma real_path (hz : b.Rstar*η/2 ≤ 1) :
    LocalPDE.Path (slow a η T.left) (slow a η T.right) (b.Rstar*η/2) 1
      (interp a b η X J) (interpD a b η χ X J W) := by
  obtain ⟨A,hA⟩ := real_slope h hz
  refine ⟨fun s hs => (interp_smooth h hs).1.continuous,
    fun x _ s hs => (interp_time h hs x).continuousWithinAt,
    fun s hs => (interp_smooth h (mem_Icc_of_Ioo hs)).1,
    fun s hs => (hA s (mem_Icc_of_Ioo hs)).1,
    fun s hs x _ => (interp_time h (mem_Icc_of_Ioo hs) x).hasDerivAt (Icc_mem_nhds hs.1 hs.2),
    fun s hs x hx => ?_,A,fun s hs => (hA s (mem_Icc_of_Ioo hs)).2⟩
  obtain ⟨hr,hu⟩ := real_small h hs
  have hR := (mul_pos h.room.Rpos h.room.ep).trans_le hr
  exact value_le (control hR.le hu _) hR ((abs_le.mpr hx).trans (by linarith)) _ _

end Rebuild
end DelayedHopf
