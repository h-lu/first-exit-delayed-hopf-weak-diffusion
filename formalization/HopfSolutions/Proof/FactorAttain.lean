module

public import HopfSolutions.Proof.FactorAvoid

/-! Attainment on the finite sublevel by lifting the circle to one closed real period. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Factor

open Metric

variable {a : Data} {b : Setup} {η χ χ₀ B K M A s t r R v u x y ε δ : ℝ}
variable {z w c : ℂ} {f g G : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {m n d : ℕ}
variable {e p : ℕ → ℝ} {U : ℕ → Trajectory} {u₀ : Trajectory}

def weighted (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (j : Extraction) (x : ℝ) :=
  Real.exp (-a.p * gap a η x / η) * amplitude a b η χ u j x

def Maximum (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (j : Extraction) :=
  IsGreatest (weightedValues a b η χ u j) (qStar a b η χ u j)

def Smooth (a : Data) (b : Setup) (χ₀ : ℝ) :=
  Uniform a χ₀ fun η χ u => ∀ x : ℝ, (x:Space) ∈ sublevel a η b.g₀ →
    ContinuousAt (fun y : ℝ => (signal a b η χ u y).2) x

lemma attain (ha : a.Valid) (hg : 0 < b.g₀) (hm : IsLeast (times a η) (tStar a η))
    {j : Extraction} (hc : ∀ x : ℝ, (x:Space) ∈ sublevel a η b.g₀ →
      ContinuousAt (weighted a b η χ u₀ j) x) : Maximum a b η χ u₀ j := by
  let S := Icc 0 (2*π) ∩ (fun y : ℝ => (y:Space)) ⁻¹' sublevel a η b.g₀
  have hs : IsCompact S := isCompact_Icc.inter_right
    ((Clock.closed_sublevel ha η b.g₀).preimage (by fun_prop))
  obtain ⟨x,hx,hx',_⟩ := minimum hm
  have hn : S.Nonempty := ⟨x,hx,Clock.sublevel_mono a η hg.le hx'⟩
  obtain ⟨y,hy,hy'⟩ := hs.exists_isMaxOn hn
    (show ContinuousOn (weighted a b η χ u₀ j) S from fun z hz => (hc _ hz.2).continuousWithinAt)
  have h : IsGreatest (weightedValues a b η χ u₀ j) (weighted a b η χ u₀ j y) := by
    refine ⟨⟨(y:Space),hy.2,rfl⟩,?_⟩
    rintro _ ⟨X,hX,rfl⟩
    let w := AddCircle.equivIco (2*π) 0 X
    have ew : ((w.val):Space) = X := AddCircle.coe_equivIco
    have hw : w.val ∈ Icc 0 (2*π) := ⟨w.property.1,by simpa using w.property.2.le⟩
    have ht := hy' (show w.val ∈ S from ⟨hw,by change (w.val:Space) ∈ sublevel a η b.g₀; rwa [ew]⟩)
    simpa only [weighted,mem_ofPred,ew] using ht
  rw [Maximum,qStar,h.isLUB.csSup_eq ⟨_,h.1⟩]
  exact h

lemma Window.cont (h : Window a b η χ u₀ x R K f) (hr : 0 < R) :
    ContinuousAt (readout a b η χ u₀) x := by
  have hc := (h.bound.an _ (mem_closedBall_self hr.le)).continuousAt.comp
    Complex.continuous_ofReal.continuousAt
  apply hc.congr
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact (h.axis _ (by rwa [mem_ball,Real.dist_eq] at hy)).2

lemma gap_cont (hl : Clock.Local a η b.g₀ r M) (hg : 0 < b.g₀)
    (hr : 0 < r) (hx : (x:Space) ∈ sublevel a η b.g₀) :
    ContinuousAt (fun y : ℝ => gap a η y) x := by
  obtain ⟨G,hG,_,he⟩ := hl x (Clock.sublevel_mono _ _ (by linarith) hx)
  have hc := Complex.continuous_re.continuousAt.comp ((hG _ (mem_ball_self hr)).continuousAt.comp
    Complex.continuous_ofReal.continuousAt)
  apply hc.congr
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact congrArg Complex.re (he _ (by rwa [mem_ball,Real.dist_eq] at hy)).2


lemma maxima (q : Transfer.Choice a χ₀ B b) (hr : 0 < R)
    (hw : Extensions a b χ₀ R K) (hs : Smooth a b χ₀) :
    Uniform a χ₀ fun η χ u => ∀ j, Maximum a b η χ u j := by
  obtain ⟨r,M,hr',_,hh⟩ := Clock.local_lattice q.lattice
  obtain ⟨_,_,hm⟩ := q.lattice.2.1
  filter_upwards [hw,hs,hh,hm] with η hη hη' hl hm' χ hc u hu j
  apply attain q.inner.margins.valid q.lattice.1 hm'.2.1
  intro x hx
  have hgap := gap_cont hl q.lattice.1 hr' hx
  have he := ((hgap.const_mul (-a.p)).div_const η).rexp
  apply he.mul
  apply ContinuousAt.const_mul
  apply ContinuousAt.norm
  cases j with
  | mixed =>
    obtain ⟨_,hw'⟩ := hη _ hc _ hu _ hx
    exact hw'.cont hr
  | forced => exact hη' _ hc _ hu _ hx

end Factor
end DelayedHopf
