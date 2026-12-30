module

public import HopfSolutions.Proof.SweepSize

/-! Regularity of the translated boundary values in time and in the complex center. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Tracks Cells Passage Spectral Modulated
variable {a : Data} {b : Setup} {η r s c A B C D R L χ χ₀ K κ ρ Y w x y M : ℝ}
variable {X : Space} {i : Channel} {j : Side} {n : ℤ} {m k d : ℕ} {z t e ξ : ℂ}
variable {U V G H : ℂ → Jet} {F : Trace} {F₀ : Frame} {J : Jet} {S : Set ℂ}
variable {P : DiskFlow.Pair} {u : Trajectory} {A₀ : Waves} {W : Space → Factors} {v : Quad}
lemma strip_add (hw : 0 < w) (hz : z ∈ strip x Y (w/2)) (he : ‖e‖ ≤ w/2) :
    z+e ∈ strip x Y w :=
  Section.within_strip hw hz (by simpa [Metric.mem_closedBall,dist_eq_norm])

lemma seed_D (q : Section.Record a η χ x Y w R K u A₀ F P) (hz : z ∈ strip x Y w)
    (X : Space) (ξ : ℂ) (m : ℕ) (i n d) :
    HasDerivAt (fun t => seed a η X ξ m F t i n d)
      (seed a η X ξ m (Section.flow a η χ F) z i n d) z := by
  have h (ξ z : ℂ) (hz : z ∈ strip x Y w) (n : ℤ) :
      HasDerivAt (fun t => lift a η X (twist a η ξ (F t)) d n)
        (lift a η X (twist a η ξ (Section.flow a η χ F z)) d n) z := by
    unfold lift twist
    exact HasDerivAt.fun_sum fun j _ => ((q.equation z hz _).mul_const _).mul_const _
  by_cases hd : d ≤ m
  · simp only [seed,truncate,ite_eq_left hd]
    cases i
    · exact h _ _ hz n
    simpa only [raw,Function.comp_apply,starRingEnd_self_apply] using!
      (h (conj ξ) _ (Section.strip_conj hz) (-n)).conj_conj
  simp only [seed,truncate,ite_eq_right hd]
  exact hasDerivAt_const ..

lemma start_D (q : Section.Record a η χ x Y w R K u A₀ F P)
    (he : ‖delta a η X ξ‖ ≤ w/2) (hz : z ∈ strip x Y (w/2)) (m : ℕ) (i n d) :
    HasDerivAt (fun t => start a η X ξ m F t i n d)
      (start a η X ξ m (Section.flow a η χ F) z i n d) z :=
  (seed_D q (strip_add q.extension.1 hz he) X ξ m i n d).comp_add_const _

lemma start_an (q : Section.Record a η χ x Y w R K u A₀ F P)
    (he : ‖delta a η X ξ‖ ≤ w/2) (m : ℕ) (i n d) :
    AnalyticOnNhd ℂ (fun t => start a η X ξ m F t i n d) (strip x Y (w/2)) :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz => (start_D q he hz m i n d).differentiableAt.differentiableWithinAt)
    (Late.strip_open x Y (w/2))

lemma start_center (q : Section.Record a η χ x Y w R K u A₀ F P)
    (he : t+delta a η X ξ ∈ strip x Y w) (hc : AnalyticAt ℂ (delta a η X) ξ)
    (m : ℕ) (i n d) : AnalyticAt ℂ (fun z => start a η X z m F t i n d) ξ := by
  have h (t ξ : ℂ) (he : t+delta a η X ξ ∈ strip x Y w)
      (hc : AnalyticAt ℂ (delta a η X) ξ) (n : ℤ) :
      AnalyticAt ℂ (fun z => lift a η X (twist a η z (F (t+delta a η X z))) d n) ξ := by
    have ht (j : ℤ) : AnalyticAt ℂ (fun z => F (t+delta a η X z) j) ξ :=
      (q.extension.2.1 j _ he).comp (f := fun z => t+delta a η X z) (analyticAt_const.add hc)
    unfold lift twist Modulated.phase
    induction offsets a η using Finset.induction_on with
    | empty => simpa using (analyticAt_const (𝕜 := ℂ) (v := (0:ℂ)) (x := ξ))
    | @insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      exact (((ht _).mul ((analyticAt_const.mul analyticAt_id).mul analyticAt_const).cexp).mul
        analyticAt_const).add ih
  by_cases hd : d ≤ m
  · simp only [start,seed,truncate,ite_eq_left hd]
    cases i
    · exact h t ξ he hc n
    have hh : AnalyticAt ℂ (delta a η X) (conj ξ) := by
      have hf := reflected_an (z := conj ξ) (f := delta a η X) (by simpa)
      simpa only [delta_flip,starRingEnd_self_apply] using hf
    have hz : conj t + delta a η X (conj ξ) ∈ strip x Y w := by
      rw [delta_flip,← map_add]
      exact Section.strip_conj he
    simpa only [raw,map_add,delta_flip] using reflected_an (h _ _ hz hh (-n))
  simp only [start,seed,truncate,ite_eq_right hd]
  exact analyticAt_const

end Sweep
end DelayedHopf
