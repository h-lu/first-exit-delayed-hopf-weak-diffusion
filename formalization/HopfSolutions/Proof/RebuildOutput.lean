module

public import HopfSolutions.Proof.RebuildPrecision

/-! Reconstruction in the original slow time, up to and including the endpoints. -/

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

variable (h : Slice a b η χ χ₀ B X T G₀ J W T.right)
include h


lemma interp_smooth (hs : s ∈ Icc (slow a η T.left) (slow a η T.right)) :
    ContDiff ℝ 2 (interp a b η X J s) ∧
    iteratedDeriv 2 (interp a b η X J s) =
      fun Z => value (bigDegree b η) (N a η) X Z
        (spaceD (N a η) (spaceD (N a η) (line (J (clock a η s)) .direct))) := by
  have hz := axis h.room.valid (clock_maps a h.room.ep T.left T.right hs)
  obtain ⟨_,_,hm⟩ := h.sol.decay
  exact smooth (data_moments (hm _ hz) _) (fun d hd n => h.sol.solution.short _ hz _ n d hd) _ _

def interpD (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (J W : ℂ → Jet) (s Z : ℝ) :=
  (1/η^3:ℝ) • value (bigDegree b η) (N a η) X Z
    (line (realD a (Growth.coeff a b η χ X) J W (clock a η s)) .direct)

lemma interp_time (hs : s ∈ Icc (slow a η T.left) (slow a η T.right)) (Z) :
    HasDerivWithinAt (fun r => interp a b η X J r Z)
      (interpD a b η χ X J W s Z) (Icc (slow a η T.left) (slow a η T.right)) s := by
  have hr := h.solved.2.1
  rw [slab_full] at hr
  obtain ⟨_,_,hq⟩ := h.sol.size
  obtain ⟨_,hb⟩ := realD_uniform hq hr h.sol.decay
  exact clock_deriv h.room.ep (time_value h.room.valid hr hb
    (clock_maps a h.room.ep T.left T.right hs) _ _ _ _ _)

lemma output (hp : Precision a b η χ₀ B R K) (hz : |Z| ≤ b.Rstar*η/2)
    (hs : s ∈ Icc (slow a η T.left) (slow a η T.right)) :
    let f := interp a b η X J s
    ‖(eps η:ℂ)*interpD a b η χ X J W s Z - (
      (s-Complex.I)*f Z +
      eps η*(a.R-Complex.I*a.D)*iteratedDeriv 2 f Z -
      beta χ*(‖f Z‖^2:ℝ)*f Z + (η:ℂ)^2*DelayedHopf.forcing a (X+(Z:Space)))‖ ≤
      Real.exp (-B/η) := by
  have ht := clock_maps a h.room.ep T.left T.right hs
  have ha := h.room.valid
  have hw := axis ha ht
  have hu := h.small _ ⟨hw,ht.2⟩
  have hr := rad_lower T h.room.Rpos h.room.ep h.room.spare hw.2.1
  have hR := (mul_pos h.room.Rpos h.room.ep).trans_le hr
  have hv := alongError_bound ha hR.le (h.defect_bound ⟨hw,ht.2⟩)
  obtain ⟨_,_,hq⟩ := h.sol.size
  obtain ⟨_,_,hm⟩ := h.sol.decay
  have hx := Tracks.reflection_axis hq h.sol.solution.good h.solved.1 ht
  have hZ : |Z| ≤ a.σ/4 := hz.trans (hp.zone.trans
    (div_le_div_of_nonneg_right (min_le_right ..) (by norm_num)))
  have hB := residual ha h.room.small h.phase hu (data_moments (hm _ hw) _) hv hx hR
    (hz.trans (div_le_div_of_nonneg_right hr zero_le_two)) hZ s X
  dsimp only
  rw [(interp_smooth h hs).2,interpD,scale_clock h.room.ep,← value_smul]
  unfold Growth.coeff
  rw [value_eq (fun _ hd => time_eq ha h.room.ep hd),slow_clock a h.room.ep]
  exact hB.trans hp.output

end Rebuild
end DelayedHopf
