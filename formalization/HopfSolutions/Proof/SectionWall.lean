module

public import HopfSolutions.Proof.SectionRecord
public import HopfSolutions.Proof.TrackTransport

/-! The same projected trace has analytic wall data and the exact physical time derivative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Section

open Contour Cells Late

variable {a : Data} {η B e χ h x Y w r K : ℝ} {F u : Trace} {t z : ℂ} {S : Set ℂ}
open Tracks Passage DiskFlow Metric
variable {m d : ℕ} {i : Channel} {n : ℤ} {A : Waves} {U : Pair}
  {v : Trajectory} {X : Space} {y M : ℝ}

def flow (a : Data) (η χ : ℝ) (F : Trace) : Trace := eqn a η χ F

def speed (a : Data) (η χ : ℝ) (X : Space) (m : ℕ) (F : Trace) : ℂ → Jet :=
  fun z => Complex.I • entry a η X m (flow a η χ F) z

lemma strip_conj (hz : z ∈ strip x Y w) : conj z ∈ strip x Y w := by
  simpa [strip] using hz

lemma wall_strip (hw : 0 < w) (hy : a.p * (y-x) ≤ Y) :
    wall a x y ⊆ strip x Y w := by
  intro z hz
  refine ⟨by rw [hz.2,sub_self,abs_zero]; exact hw,?_⟩
  exact hz.1.2.2.trans_lt (by rw [hz.2]; linarith)

lemma wall_convex (a : Data) (x y : ℝ) : Convex ℝ (wall a x y) := by
  intro z hz u hu c d hc hd h
  refine ⟨convex_triangle a x y hz.1 hu.1 hc hd h,?_⟩
  rw [Complex.add_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul,
    hz.2,hu.2,← add_mul,h,one_mul]

namespace Record
variable (q : Record a η χ x Y w r K v A F U)
include q

lemma band_D (hz : z ∈ strip x Y w) (X : Space) (n d) :
    HasDerivAt (fun t => bandTaylor a η F t X n d)
      (bandTaylor a η (flow a η χ F) z X n d) z := by
  unfold bandTaylor
  exact HasDerivAt.fun_sum (fun j _ => (q.equation z hz _).mul_const _)

lemma entry_D (hz : z ∈ strip x Y w) (X : Space) (m : ℕ) (i n d) :
    HasDerivAt (fun t => entry a η X m F t i n d)
      (entry a η X m (flow a η χ F) z i n d) z := by
  by_cases hd : d ≤ m
  · simp only [entry,truncate,ite_eq_left hd]
    cases i with
    | direct => exact q.band_D hz X n d
    | reflected =>
      simpa only [initialJet,Function.comp_apply,starRingEnd_self_apply] using!
        (q.band_D (strip_conj hz) X (-n) d).conj_conj
  simp only [entry,truncate,ite_eq_right hd]
  exact hasDerivAt_const .. 

lemma entry_analytic (X : Space) (m : ℕ) (i n d) :
    AnalyticOnNhd ℂ (fun t => entry a η X m F t i n d) (strip x Y w) :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz => (q.entry_D hz X m i n d).differentiableAt.differentiableWithinAt)
    (strip_open x Y w)

lemma speed_analytic (X : Space) (m : ℕ) (i n d) :
    AnalyticOnNhd ℂ (fun t => speed a η χ X m F t i n d) (strip x Y w) := by
  intro z hz
  have hd := (q.entry_analytic X m i n d).deriv z hz
  apply (analyticAt_const.mul hd).congr
  filter_upwards [(strip_open x Y w).eventually_mem hz] with t ht
  exact congrArg (Complex.I * ·) (q.entry_D ht X m i n d).deriv
end Record

end Section
end DelayedHopf
