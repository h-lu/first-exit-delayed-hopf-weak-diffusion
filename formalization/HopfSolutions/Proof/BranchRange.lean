module

public import HopfSolutions.Proof.BranchBoundary
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! Existence of the inverse over the whole slit, with a continuous limit at the tip. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Hyperbolic

lemma image_closed {s : Set ℂ} (hc : IsClosed s) (hs : s ⊆ V) :
    IsClosed (f '' s) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro w hw
  let C := ‖w‖ + 1
  let A := s ∩ Metric.closedBall 0 (C + (8 + 2*π))
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_left hc
  have hwA : w ∈ (f '' A)ᶜ := fun h => hw (Set.image_mono inter_subset_left h)
  have hwC : w ∈ Metric.ball (0 : ℂ) C := by simp [Metric.mem_ball, C]
  refine mem_of_superset (inter_mem (Metric.isOpen_ball.mem_nhds hwC)
    ((hA.image cont).isClosed.isOpen_compl.mem_nhds hwA)) ?_
  rintro u ⟨hu,hn⟩ ⟨z,hz,rfl⟩
  simp only [Metric.mem_ball, dist_zero_right] at hu
  exact hn ⟨z, ⟨hz, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (growth (hs hz)).trans (add_le_add_left hu.le _)⟩, rfl⟩

lemma image_open : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  rw [← (deriv z).map_nhds_eq (derivative_ne hz)]
  exact image_mem_map (open_U.mem_nhds hz)

lemma surj : Complex.slitPlane ⊆ f '' U := by
  have h := (Complex.starConvex_one_slitPlane.isPathConnected
    Complex.one_mem_slitPlane).isConnected.isPreconnected
  apply h.subset_left_of_subset_union image_open (image_closed closed_V Subset.rfl).isOpen_compl
    (Set.disjoint_left.mpr fun _ hu hn => hn (Set.image_mono subset_V hu))
  · intro w hw
    by_cases hm : w ∈ f '' V
    · obtain ⟨z,hz,rfl⟩ := hm
      exact Or.inl ⟨z,member hz hw,rfl⟩
    · exact Or.inr hm
  · have h1 := real_mem (show (0:ℝ) < 1 by norm_num)
    exact ⟨_,maps h1,_,h1,rfl⟩

def root : ℂ → ℂ := Function.invFunOn f U

variable {w z : ℂ}

lemma root_mem (h : w ∈ Complex.slitPlane) : root w ∈ U :=
  (Function.invFunOn_pos (surj h)).1

lemma root_right (h : w ∈ Complex.slitPlane) : f (root w) = w :=
  (Function.invFunOn_pos (surj h)).2

lemma root_left (h : z ∈ U) : root (f z) = z :=
  injective (root_mem (maps h)) h (root_right (maps h))

lemma root_conj (h : w ∈ Complex.slitPlane) : root (conj w) = conj (root w) := by
  have e : f (conj (root w)) = conj w := by rw [f_conj,root_right h]
  exact e ▸ root_left (conj_mem (root_mem h))

lemma root_limit {x : ℂ} (hu : ∀ z ∈ V, f z = w → z = x) :
    Tendsto root (𝓝[Complex.slitPlane] w) (𝓝 x) := by
  rw [tendsto_nhds]
  intro s hs hx
  have hn : w ∈ (f '' (V ∩ sᶜ))ᶜ := by
    rintro ⟨z,⟨hz,hn⟩,he⟩
    exact hn ((hu z hz he).symm ▸ hx)
  have ho := (image_closed (closed_V.inter hs.isClosed_compl)
    inter_subset_left).isOpen_compl.mem_nhds hn
  filter_upwards [mem_nhdsWithin_of_mem_nhds ho,self_mem_nhdsWithin] with y hy hy'
  by_contra hn'
  exact hy ⟨root y,⟨subset_V (root_mem hy'),hn'⟩,root_right hy'⟩

lemma root_zero : Tendsto root (𝓝[Complex.slitPlane] 0) (𝓝 0) :=
  root_limit fun _ h e => zero_only h e

lemma root_cont (h : w ∈ Complex.slitPlane) : ContinuousAt root w := by
  have hh := root_limit (w := w) (x := root w) fun z hz he =>
    injective (member hz (he.symm ▸ h)) (root_mem h) (he.trans (root_right h).symm)
  rw [nhdsWithin_eq_nhds.mpr (Complex.isOpen_slitPlane.mem_nhds h)] at hh
  exact hh

lemma root_deriv (h : w ∈ Complex.slitPlane) :
    HasStrictDerivAt root (Complex.cosh (root w) - 1)⁻¹ w :=
  (deriv (root w)).of_local_left_inverse (root_cont h) (derivative_ne (root_mem h))
    (eventually_of_mem (Complex.isOpen_slitPlane.mem_nhds h) fun _ hm => root_right hm)

lemma root_analytic : AnalyticOnNhd ℂ root Complex.slitPlane :=
  DifferentiableOn.analyticOnNhd (fun _ h =>
    (root_deriv h).hasDerivAt.differentiableAt.differentiableWithinAt)
      Complex.isOpen_slitPlane

end Hyperbolic
end DelayedHopf
