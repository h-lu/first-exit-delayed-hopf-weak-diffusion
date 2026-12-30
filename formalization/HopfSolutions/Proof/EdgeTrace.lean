module

public import HopfSolutions.Proof.EdgeSeries

/-! Analytic identity on the complete entrance segment, including the reflected values. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Edge

open Passage Taylor Tracks Growth Carrier

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {u : Trajectory} {U : DiskFlow.Pair} {F : Trace} {m d : ℕ} {n : ℤ}
variable {f g : ℤ → ℂ}

lemma wall_outer (hs : Shape a b η B F₀) (hρ : Atlas.Size a b.h₀ ρ)
    (ht : t ∈ wall a F₀.left F₀.right) : ρ ≤ F₀.dist a t := by
  have hh := (lt_min_iff.mp hρ.small).1
  have hu := (lt_min_iff.mp (lt_min_iff.mp hρ.small).2).1
  cases hc : F₀.center with
  | none => simp [Frame.dist,hc,hu.le]
  | some x =>
    have he := hs.center x hc
    have hm (z : ℂ) (hz : z.re = F₀.left) : ρ ≤ ‖gapUp a x z‖ := by
      apply le_trans _ (Complex.re_le_norm _)
      rw [upper_re,hz,he]
      linarith [hs.lower,hρ.pos]
    rw [Atlas.dist_form hc]
    exact le_min hu.le (le_min (hm _ ht.2) (hm _ (by rw [Complex.conj_re,ht.2])))

lemma extended_real (ha : a.Valid) (hA : CarrierPair a η χ A)
    (hW : ContinuedFamily a η χ A W) (X : Space) (j : Side) (x : ℝ) :
    extended a W X x .direct j = A j x X := by
  have h := hW X
  dsimp only at h
  split at h
  · rename_i he
    simp only [extended,Channel.coeff,id_eq,h,mul_zero,vanishes ha hA he]
  simp only [extended,Channel.coeff,id_eq,(h.1 j).2.2.1]
  rw [← mul_assoc,← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero,one_mul]

lemma branch_an (hW : ContinuedFamily a η χ A W) (ht : onBranch a η X t) (j : Side) :
    AnalyticAt ℂ (fun w => extended a W X w .direct j) t := by
  have h := hW X
  dsimp only at h ht
  split at h
  · simp only [extended,Channel.coeff,id_eq,h,mul_zero]
    exact analyticAt_const
  rename_i hn
  have hw := (h.1 j).1 _ (ht.resolve_left hn)
  exact (analyticAt_const.mul analyticAt_id).cexp.mul
    (hw.comp ((DiskFlow.product_entire a).analyticAt _))

lemma agreement (hs : Shape a b η B F₀) (hρ : Atlas.Size a b.h₀ ρ)
    (hc : Atlas.Cover a η χ W v X F₀ ρ κ C) (hk : 0 < κ)
    (hA : CarrierPair a η χ A) (hW : ContinuedFamily a η χ A W)
    (q : Section.Record a η χ F₀.left (3*a.Y/2) w R K u A F U)
    (ht : t ∈ wall a F₀.left F₀.right) (j : Side) :
    coef (fun x : ℝ => U j t (X+(x:Space))) =
      Field.coefficients a η χ W v X .outer t .direct j := by
  have he := q.extension.1
  apply coef_eq
  filter_upwards [Metric.ball_mem_nhds 0 (mul_pos hk hρ.pos)] with x hx
  have ha : AnalyticOnNhd ℂ (fun w => U j w (X+(x:Space))) (wall a F₀.left F₀.right) :=
    fun z hz => (ContinuousMap.evalCLM ℂ (M := ℂ) (X+(x:Space))).analyticAt _ |>.comp
      ((q.carrier j).1 z (Section.wall_strip he hs.height.le hz))
  have hb : AnalyticOnNhd ℂ (fun w => extended a W (X+(x:Space)) w .direct j)
      (wall a F₀.left F₀.right) := by
    intro z hz
    have hr := wall_outer hs hρ hz
    apply branch_an hW
    apply (hc.outer z hz.1 hr).self_of_nhds.domain x
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hx
    exact hx.le.trans (mul_le_mul_of_nonneg_left hr hk.le)
  have h₀ : (F₀.left:ℂ) ∈ wall a F₀.left F₀.right :=
    ⟨axis hs.valid (left_mem_Icc.mpr hs.ordered.le),rfl⟩
  refine Theta.real_germ ha hb (Section.wall_convex ..).isPreconnected h₀ ?_ ht
  filter_upwards [Metric.ball_mem_nhds F₀.left he] with s hs'
  rw [Metric.mem_ball,Real.dist_eq] at hs'
  exact ((q.carrier j).2 s hs' _).trans (extended_real hs.valid hA hW _ j s).symm

end Edge
end DelayedHopf
