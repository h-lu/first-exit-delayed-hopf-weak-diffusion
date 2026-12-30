module

public import HopfSolutions.Proof.FactorLimit

/-! A separating circle shared by the tail of the sequence, with no zeros off the exceptional set. -/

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

variable {Y : ℕ → ℝ}

lemma separating (ha : AnalyticOnNhd ℂ f (ball c R)) (hr : 0 < R)
    (h : ¬ ∀ᶠ z in 𝓝 c, f z = 0) {E : Prop} (he : E → f c ≠ 0) :
    ∃ r v : ℝ, 0 < r ∧ 5*r ≤ R ∧ 0 < v ∧
      (∀ z ∈ sphere c r, v ≤ ‖f z‖) ∧ (E → ∀ z ∈ closedBall c r, v ≤ ‖f z‖) := by
  have hh := (ha _ (mem_ball_self hr)).eventually_eq_zero_or_eventually_ne_zero.resolve_left h
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhdsWithin_iff.mp hh
  let r := min (s/2) (R/6)
  have hr' : 0 < r := by unfold r; positivity
  have h₁ : r < R := (min_le_right _ _).trans_lt (by linarith)
  have h₂ : r < s := (min_le_left _ _).trans_lt (by linarith)
  let S := if E then closedBall c r else sphere c r
  have hc : IsCompact S := by
    unfold S
    split
    · exact isCompact_closedBall ..
    exact isCompact_sphere ..
  have ht : S ⊆ closedBall c r := by
    unfold S
    split
    · exact Subset.rfl
    exact sphere_subset_closedBall
  have hu : ∀ z ∈ S, 0 < ‖f z‖ := by
    intro z hz
    apply norm_pos_iff.mpr
    by_cases hm : z = c
    · subst z
      apply he
      by_contra hn
      simp [S,hn,hr'.ne] at hz
    exact hs' ⟨closedBall_subset_ball h₂ (ht hz),hm⟩
  obtain ⟨v,hv,hv'⟩ := hc.exists_forall_le'
    (ha.continuousOn.norm.mono (ht.trans (closedBall_subset_ball h₁))) hu
  refine ⟨r,v,hr',by linarith [show r ≤ R/6 from min_le_right ..],hv,?_,?_⟩
  · intro z hz
    apply hv'
    unfold S
    split
    · exact sphere_subset_closedBall hz
    exact hz
  intro hE
  simpa only [S,ite_eq_left hE] using hv'

lemma Converges.separate (h : Converges a b e p U x R K F f) (q : Transfer.Choice a χ₀ B b)
    (law : ArcLaw) (hs : Sequence a b e p U Y) (hy : Tendsto Y atTop (𝓝 x)) :
    ∃ r v : ℝ, 0 < r ∧ 5*r ≤ R ∧ 0 < v ∧ ∀ᶠ k in atTop,
      (∀ z ∈ sphere (x:ℂ) r, v ≤ ‖F k z‖) ∧
      (a.p ∉ exceptional → ∀ z ∈ ball (x:ℂ) r, F k z ≠ 0) := by
  obtain ⟨r,v,hr,hr',hv,hv',he⟩ := separating h.an h.pos (h.nonzero q law hs) (h.off q law hs hy)
  refine ⟨r,v/2,hr,hr',half_pos hv,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.uniform (v/2) (half_pos hv)] with k hk
  have hu (z) (hz : z ∈ closedBall (x:ℂ) r) (h₁ : v ≤ ‖f z‖) : v/2 ≤ ‖F k z‖ := by
    have hh := hk z (closedBall_subset_closedBall (by linarith : r ≤ R) hz)
    rw [dist_eq_norm] at hh
    linarith [norm_sub_norm_le (f z) (F k z)]
  exact ⟨fun z hz => hu _ (sphere_subset_closedBall hz) (hv' _ hz),
    fun hn z hz => norm_pos_iff.mp ((half_pos hv).trans_le
      (hu z (ball_subset_closedBall hz) (he hn z (ball_subset_closedBall hz))))⟩

end Factor
end DelayedHopf
