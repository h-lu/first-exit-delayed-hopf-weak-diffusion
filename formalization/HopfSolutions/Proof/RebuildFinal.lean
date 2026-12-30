module

public import HopfSolutions.Proof.RebuildOutput

/-! The physical reconstruction for any completed slice satisfying the real-axis size estimate. -/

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


theorem reconstruction (ho : T.left ≤ T.right) (hy : a.p*(T.right-T.left) ≤ Y)
    (q : Section.Record a η χ T.left Y w₀ R K u₀ A₀ G₀ P₀)
    (hr : 0 < R) (hk : 0 < K) (hp : Precision a b η χ₀ B R K)
    (hw : Icc (slow a η T.left) (slow a η T.right) ⊆ a.window)
    (hsize : ∀ t ∈ Icc T.left T.right,
      JetBound (bigDegree b η) (T.rad b η t) (L₀*Real.sqrt η) (J t)) :
    Reconstruction a b η χ B L₀ u₀ X T J := by
  have he (s) (hs : s ∈ Icc (slow a η T.left) (slow a η T.right)) :
      reconstructed a b η X J s = interp a b η X J s :=
    funext fun Z => (rec_sum h hs Z).tsum_eq
  have hi := left_mem_Icc.mpr ((slow_mono (a := a) h.room.ep).monotone ho)
  refine ⟨hw,?_⟩
  intro Z hz
  constructor
  · rw [he _ hi]
    exact input h ho hy q hr hk hp hz
  intro s hs
  have ht := clock_maps a h.room.ep T.left T.right hs
  have hu := rad_lower T h.room.Rpos h.room.ep h.room.spare ht.2
  have hR := (mul_pos h.room.Rpos h.room.ep).trans_le hu
  have hd := (interp_time h hs Z).congr
    (f₁ := fun r => reconstructed a b η X J r Z)
    (fun r hr => congrFun (he r hr) Z) (congrFun (he s hs) Z)
  refine ⟨(rec_sum h hs Z).summable,?_⟩
  rw [he s hs]
  exact ⟨value_le (control hR.le (hsize _ ht) _) hR (by linarith) _ _,
    (interp_smooth h hs).1.contDiffAt,_,hd,output h hp hz hs⟩

end Rebuild
end DelayedHopf
