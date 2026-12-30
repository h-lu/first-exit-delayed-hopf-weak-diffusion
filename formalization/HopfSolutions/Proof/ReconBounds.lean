module

public import HopfSolutions.Proof.ReconSpatial
public import HopfSolutions.Proof.ApexMode

/-! Physical gradient and residual bounds for the reconstructed slice. -/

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

def gradCost (a : Data) (b : Setup) := 2/Real.sqrt a.D + (b.Cstar+1)

variable (h : Slice a b η χ χ₀ B X T G₀ J W T.right)
include h


lemma grad_scale (hn : Real.sqrt a.D*η^2*(N a η:ℝ) ≤ 2) (hr : b.Rstar*η ≤ r) :
    η^2*(‖(N a η:ℂ)‖ + bigDegree b η/r) ≤ gradCost a b := by
  have ep := h.room.ep
  have hd := Real.sqrt_pos.mpr h.room.valid.D_pos
  have hp : 0 < (N a η:ℝ) := by exact_mod_cast h.room.pos
  have hh : η ≤ r := (le_mul_of_one_le_left ep.le h.room.Rgt.le).trans hr
  rw [mul_add,gradCost,Complex.norm_intCast,abs_of_pos hp]
  refine add_le_add ((le_div_iff₀ hd).mpr (by linarith only [hn])) ?_
  refine le_trans ?_ (degree_upper h.room.Cgt ep h.room.small.2)
  rw [← mul_div_assoc,div_le_iff₀ (ep.trans_le hh)]
  linarith only [mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (bigDegree b η:ℝ)*η by positivity)]

lemma real_grad (hn : Real.sqrt a.D*η^2*(N a η:ℝ) ≤ 2)
    (hs : s ∈ Icc (slow a η T.left) (slow a η T.right)) (hz : |Z| ≤ b.Rstar*η/2) :
    ‖LocalPDE.grad (η^2) (interp a b η X J s) Z‖ ≤ gradCost a b := by
  obtain ⟨hr,hu⟩ := real_small h hs
  have hR := (mul_pos h.room.Rpos h.room.ep).trans_le hr
  have ha := axis h.room.valid (clock_maps a h.room.ep T.left T.right hs)
  obtain ⟨_,_,hm⟩ := h.sol.decay
  have hf := data_moments (hm _ ha) .direct
  have he : ShortRows (bigDegree b η) (line (J (clock a η s)) .direct) :=
    fun d hd n => h.sol.solution.short _ ha _ n d hd
  have hd : HasDerivAt (interp a b η X J s) _ Z := hf.deriv he (N a η) X Z
  rw [LocalPDE.grad,hd.deriv,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (value_grad he hf (control hR.le hu _) hR
    (hz.trans (by linarith)) _ _) (sq_nonneg _)).trans (grad_scale h hn hr)

lemma approx (ho : T.left ≤ T.right) (hy : a.p*(T.right-T.left) ≤ Y)
    (q : Section.Record a η χ T.left Y w₀ R K u₀ A₀ G₀ P₀)
    (hr : 0 < R) (hk : 0 < K) (hp : Precision a b η χ₀ B R K) (hz : b.Rstar*η/2 ≤ 1) :
    LocalPDE.Approx a η χ X (slow a η T.left) (slow a η T.right) (b.Rstar*η/2) 1
      (Real.exp (-B/η)) u₀ (interp a b η X J) (interpD a b η χ X J W) :=
  ⟨real_path h hz,fun _ hx => input h ho hy q hr hk hp (abs_le.mpr hx),
    fun _ hs _ hx => output h hp (abs_le.mpr hx) (mem_Icc_of_Ioo hs)⟩

end Rebuild
end DelayedHopf
