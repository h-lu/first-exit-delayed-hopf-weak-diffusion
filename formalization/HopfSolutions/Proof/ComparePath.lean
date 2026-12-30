module

public import HopfSolutions.Proof.CompareMass

/-! Differentiation of localized energy using only fixed-scale bounds on the time derivative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace LocalPDE

open DampingEnergy
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D M K L l r s t x y R H q h : ℝ}
variable {u v w g f : ℝ → ℂ} {P Q U V : ℝ → ℝ → ℂ} {X : Space} {u₀ : Trajectory}

structure Path (l h r M : ℝ) (U V : ℝ → ℝ → ℂ) : Prop where
  space : ∀ s ∈ Icc l h, Continuous (U s)
  time : ∀ x ∈ Icc (-r) r, ContinuousOn (fun s => U s x) (Icc l h)
  smooth : ∀ s ∈ Ioo l h, ContDiff ℝ 2 (U s)
  slope : ∀ s ∈ Ioo l h, Continuous (V s)
  deriv : ∀ s ∈ Ioo l h, ∀ x ∈ Icc (-r) r, HasDerivAt (fun t => U t x) (V s x) s
  bound : ∀ s ∈ Icc l h, ∀ x ∈ Icc (-r) r, ‖U s x‖ ≤ M
  finite : ∃ A : ℝ, ∀ s ∈ Ioo l h, ∀ x ∈ Icc (-r) r, ‖V s x‖ ≤ A

namespace Path
variable (p : Path l h r M U V)
include p

lemma sub (q : Path l h r K P Q) : Path l h r (M+K) (U-P) (V-Q) := by
  obtain ⟨A,ha⟩ := p.finite
  obtain ⟨B,hb⟩ := q.finite
  exact ⟨fun _ ht => (p.space _ ht).sub (q.space _ ht),fun _ hx => (p.time _ hx).sub (q.time _ hx),
    fun _ ht => (p.smooth _ ht).sub (q.smooth _ ht),fun _ ht => (p.slope _ ht).sub (q.slope _ ht),
    fun _ ht _ hx => (p.deriv _ ht _ hx).sub (q.deriv _ ht _ hx),
    fun _ ht _ hx => (norm_sub_le ..).trans (add_le_add (p.bound _ ht _ hx) (q.bound _ ht _ hx)),
    A+B,fun _ ht _ hx => (norm_sub_le ..).trans (add_le_add (ha _ ht _ hx) (hb _ ht _ hx))⟩

lemma continuous (hr : 0 ≤ r) (δ : ℝ) :
    ContinuousOn (fun s => mass δ r (U s)) (Icc l h) := by
  simp only [mass,intervalIntegral.integral_of_le (neg_le_self hr)]
  refine continuousOn_of_dominated (F := fun s => density δ r (U s)) (bound := fun _ => M^2)
    (fun s hs => (density_cont (p.space s hs) δ r).aestronglyMeasurable)
    (fun s hs => ?_) (integrable_const _) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hi := Ioc_subset_Icc_self hx
    rw [Real.norm_of_nonneg (show 0 ≤ density δ r (U s) x by unfold density; positivity)]
    exact density_bound hi (p.bound s hs x hi) _
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact continuousOn_const.mul ((p.time x (Ioc_subset_Icc_self hx)).norm.pow 2)

lemma density_deriv (hs : s ∈ Ioo l h) (hx : x ∈ Icc (-r) r) (δ : ℝ) :
    HasDerivAt (fun t => density δ r (U t) x) (2*motion δ r (U s) (V s) x) s := by
  have ht := p.deriv s hs x hx
  have hv := ht.inner ℝ ht
  simp only [real_inner_self_eq_norm_sq] at hv
  convert hv.const_mul (cutoff δ r x^2) using 1
  · rfl
  unfold motion dot
  rw [real_inner_comm (V s x)]
  ring

end Path


namespace Path
variable (p : Path l h r M U V)
include p

lemma mass_deriv (hr : 0 ≤ r) (hs : s ∈ Ioo l h) (δ : ℝ) :
    HasDerivAt (fun t => mass δ r (U t)) (2*work δ r (U s) (V s)) s := by
  obtain ⟨A,ha⟩ := p.finite
  have hn := Ioo_mem_nhds hs.1 hs.2
  have hc : ∀ᶠ t in 𝓝 s, Continuous (density δ r (U t)) :=
    (eventually_mem_set.mpr hn).mono fun t ht => density_cont (p.space t (mem_Icc_of_Ioo ht)) _ _
  have hu := p.space s (mem_Icc_of_Ioo hs)
  simp only [mass,work,intervalIntegral.integral_of_le (neg_le_self hr),← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t => density δ r (U t)) (F' := fun t x => 2*motion δ r (U t) (V t) x)
    (bound := fun _ => 2*(M*A)) hn (hc.mono fun _ ht => ht.aestronglyMeasurable)
    (density_cont hu δ r |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((continuous_const.mul (motion_cont hu (p.slope s hs) δ r)).aestronglyMeasurable)
    ?_ (integrable_const _) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx t ht
    have hi := Ioc_subset_Icc_self hx
    have hw := cutoff_range hi δ
    have hb := p.bound t (mem_Icc_of_Ioo ht) x hi
    rw [motion,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos zero_lt_two,abs_of_nonneg (sq_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hw.1 (hw.2.trans (decay_le ..)))).trans
    exact (abs_real_inner_le_norm ..).trans
      (mul_le_mul hb (ha t ht x hi) (norm_nonneg _) ((norm_nonneg _).trans hb))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx t ht
  exact p.density_deriv ht (Ioc_subset_Icc_self hx) δ
end Path
end LocalPDE
end DelayedHopf
