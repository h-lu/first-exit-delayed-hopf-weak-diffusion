module

public import HopfSolutions.Proof.RecenterBudget
public import HopfSolutions.Proof.SweepBoundary

/-! Analytic differentiation of the common Fourier input in both fields. -/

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

open Modulated Metric

lemma phase_d (n : ℤ) (z : ℂ) :
    HasDerivAt (fun ξ => Modulated.phase ξ n) (Modulated.phase z n * (Complex.I*n)) z := by
  unfold Modulated.phase
  convert (((hasDerivAt_id' z).const_mul (n:ℂ)).mul_const Complex.I).cexp using 1
  ring

lemma term_d (n : ℤ) (z : ℂ) (X : Space) (d : ℕ) :
    HasDerivAt (fun ξ => Modulated.phase ξ n * charTaylor X n d)
      (((d:ℂ)+1) * (Modulated.phase z n * charTaylor X n (d+1))) z := by
  convert (phase_d n z).mul_const (charTaylor X n d) using 1
  rw [mul_left_comm, char_step]
  ring

lemma sample_d {u : ℤ → ℂ} (hu : StripBound R B u) (hz : ‖z‖ < R/2) (hr : 0 < R)
    (X : Space) (d : ℕ) :
    HasDerivAt (fun ξ => sample u X ξ d) (gradient (sample u X z) d) z := by
  have hi := mem_ball_zero_iff.mpr hz
  rw [gradient,sample,← tsum_mul_left]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun j ξ => u j*Modulated.phase ξ j*charTaylor X j d)
    (g' := fun j ξ => ((d:ℂ)+1)*(u j*Modulated.phase ξ j*charTaylor X j (d+1)))
    ((hu.1.div_const ((R/2)^(d+1))).mul_left ‖(d:ℂ)+1‖)
    isOpen_ball (convex_ball _ _).isPreconnected ?_ ?_ hi (summed hu hz.le hr X d) hi
  · intro j w _
    simp only [mul_assoc]
    rw [mul_left_comm ((d:ℂ)+1)]
    exact (term_d j w X d).const_mul _
  intro j w hw
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (Modulated.major (mem_ball_zero_iff.mp hw).le hr u X _ _) (norm_nonneg _)

lemma supply_d (ha : a.Valid) (hz : ‖z‖ < a.σ/4) (X : Space) (i d) :
    HasDerivAt (fun ξ => supply a X ξ i d) (gradient (supply a X z i) d) z := by
  rw [show a.σ/4=a.σ/2/2 by ring] at hz
  cases i
  · exact sample_d (source_strip ha) hz (half_pos ha.σ_pos) X d
  have h := (sample_d (source_strip ha)
    (show ‖conj z‖ < a.σ/2/2 by simpa) (half_pos ha.σ_pos) X d).conj_conj
  simpa only [supply,Channel.coeff,Function.comp_def,starRingEnd_self_apply,gradient,map_mul,map_add,map_natCast,map_one]
    using! h

end Recenter
end DelayedHopf
