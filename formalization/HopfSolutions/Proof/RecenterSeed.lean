module

public import HopfSolutions.Proof.RecenterSupply

/-! Displacement and time differentiation of a moving initial section. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Recenter

open Tracks Spectral Passage Growth Dependence
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

open Sweep Modulated

lemma lift_d {u : ℂ → ℤ → ℂ} {v : ℤ → ℂ}
    (h : ∀ j, HasDerivAt (fun z => u z j) (c*v j) ξ) (a : Data) (η : ℝ) (X : Space) (d n) :
    HasDerivAt (fun z => lift a η X (twist a η z (u z)) d n)
      (((d:ℂ)+1)*lift a η X (twist a η ξ (u ξ)) (d+1) n +
        c * lift a η X (twist a η ξ v) d n) ξ := by
  simp only [lift,twist,Finset.mul_sum,← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun j hj => ?_
  rw [Cells.off_at hj]
  simp only [mul_assoc]
  convert (h (n*N a η+j)).mul (term_d j ξ X d) using 1
  ring

variable {Y w₀ : ℝ} {A₀ : Waves} {u₀ : Trajectory} {P₀ : DiskFlow.Pair}

lemma raw_d (q : Section.Record a η χ x Y w₀ R K u₀ A₀ G P₀)
    (hz : z+delta a η X ξ ∈ strip x Y w₀) (hd : HasDerivAt (delta a η X) c ξ)
    (i n d) :
    HasDerivAt (fun w => raw a η X w G (z+delta a η X w) i n d)
      (dy (raw a η X ξ G (z+delta a η X ξ)) i n d +
        c * raw a η X ξ (Section.flow a η χ G) (z+delta a η X ξ) i n d) ξ := by
  have h (t w v : ℂ) (ht : t+delta a η X w ∈ strip x Y w₀)
      (he : HasDerivAt (delta a η X) v w) (j : ℤ) :
      HasDerivAt (fun u => G (t+delta a η X u) j)
        (v*Section.flow a η χ G (t+delta a η X w) j) w := by
    rw [mul_comm]
    exact (q.equation _ ht j).comp w (he.const_add t)
  cases i
  · exact lift_d (h z ξ c hz hd) a η X d n
  have hd' : HasDerivAt (delta a η X) (conj c) (conj ξ) := by
    simpa only [Function.comp_def,delta_flip,starRingEnd_self_apply] using hd.conj_conj
  have hz' : conj z + delta a η X (conj ξ) ∈ strip x Y w₀ := by
    rw [delta_flip,← map_add]; exact Section.strip_conj hz
  have hh := (lift_d (h _ _ _ hz' hd') a η X d (-n)).conj_conj
  simpa only [Function.comp_def,starRingEnd_self_apply,dy,gradient,raw,map_add,map_mul,
    map_one,map_natCast,delta_flip] using! hh

end Recenter
end DelayedHopf
