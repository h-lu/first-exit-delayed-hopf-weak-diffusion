module

public import HopfSolutions.Proof.RigidLocal
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! Interior estimates and compactness for analytic functions on a fixed complex disk. -/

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

structure Bound (f : ℂ → ℂ) (c : ℂ) (R K : ℝ) : Prop where
  an : AnalyticOnNhd ℂ f (closedBall c R)
  le : ∀ z ∈ closedBall c R, ‖f z‖ ≤ K

lemma maximum (ha : AnalyticOnNhd ℂ f (closedBall c R)) (hr : 0 < R)
    (hu : ∀ z ∈ sphere c R, ‖f z‖ ≤ K) : Bound f c R K := by
  refine ⟨ha,fun z hz => Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (ha.differentiableOn.diffContOnCl_ball Subset.rfl) ?_ ?_⟩
  · rwa [frontier_ball c hr.ne']
  rwa [closure_ball c hr.ne']

namespace Bound
variable (h : Bound f c R K)
include h

lemma sub (hs : r + dist z c ≤ R) : Bound f z r K :=
  ⟨h.an.mono (closedBall_subset_closedBall' hs),fun _ hw =>
    h.le _ (closedBall_subset_closedBall' hs hw)⟩

lemma mono (hs : r ≤ R) : Bound f c r K := h.sub (by simpa)

lemma deriv (hr : 0 < r) (hs : r + dist z c ≤ R) :
    ‖_root_.deriv f z‖ ≤ K/r :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    ((h.sub hs).an.differentiableOn.diffContOnCl_ball Subset.rfl)
    (fun w hw => (h.sub hs).le w (sphere_subset_closedBall hw))

lemma lip (hr : 0 < r) (hs : r+s ≤ R) (hz : z ∈ closedBall c s) (hw : w ∈ closedBall c s) :
    dist (f z) (f w) ≤ K/r * dist z w := by
  have hm : s ≤ R := by linarith
  rw [dist_eq_norm,dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u hu => ((h.mono hm).an _ hu).differentiableAt)
    (fun _ hu => h.deriv hr ((add_le_add le_rfl (mem_closedBall.mp hu)).trans hs))
      (convex_closedBall _ _) hw hz

end Bound


lemma compact_disk (hK : 0 < K) (hr : 0 < r) (hs : r+s ≤ R)
    (hh : ∀ᶠ n in atTop, Bound (F n) c R K) :
    ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧
      TendstoUniformlyOn (F ∘ φ) f atTop (closedBall c s) := by
  let S := closedBall c s
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let A : Set (BoundedContinuousFunction S ℂ) := {g |
    (∀ z, ‖g z‖ ≤ K) ∧ ∀ z w, dist (g z) (g w) ≤ K/r * dist z w}
  have he : Equicontinuous (fun g : A => (g.val : S → ℂ)) := by
    intro z
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε/(K/r),by positivity,fun w hw g => ?_⟩
    refine (g.property.2 z w).trans_lt ?_
    rw [dist_comm,mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hw
  have hc := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall (0:ℂ) K) A
    (fun g z hg => by simpa [mem_closedBall] using hg.1 z) he
  let W : ℕ → BoundedContinuousFunction S ℂ := fun n =>
    if hn : Bound (F n) c R K then
      BoundedContinuousFunction.mkOfCompact
        ⟨fun z => F n z, (hn.mono (by linarith : s ≤ R)).an.continuousOn.domRestrict⟩
    else 0
  have hw : ∀ᶠ n in atTop, W n ∈ closure A := by
    filter_upwards [hh] with n hn
    apply subset_closure
    rw [show W n = _ from dite_eq_left hn]
    exact ⟨fun z => (hn.mono (by linarith : s ≤ R)).le _ z.property,
      fun z w => hn.lip hr hs z.property w.property⟩
  obtain ⟨g,_,φ,hφ,ht⟩ := hc.tendsto_subseq' hw.frequently
  have ht' := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht
  refine ⟨φ,fun z => if hz : z ∈ S then g ⟨z,hz⟩ else 0,hφ,?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hφ.tendsto_atTop.eventually hh,Metric.tendstoUniformly_iff.mp ht' ε hε]
    with n hn hh' z hz
  rw [dite_eq_left hz]
  have hu := hh' ⟨z,hz⟩
  simp only [Function.comp_apply,W,dite_eq_left hn] at hu
  exact hu

end Factor
end DelayedHopf
