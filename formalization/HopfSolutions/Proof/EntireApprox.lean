module

public import HopfSolutions.Proof.Basic
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! Uniform limits of entire functions on the closed sector. This supports primitives right up to its boundary. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


def Approximable (S : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z ∈ S, ‖f z - g z‖ ≤ ε

namespace Approximable
variable {S U : Set ℂ} {f g : ℂ → ℂ}

lemma of_entire (h : Differentiable ℂ f) : Approximable S f :=
  fun _ hε => ⟨f,h,fun _ _ => by simpa only [sub_self,norm_zero] using hε.le⟩

lemma const (c : ℂ) : Approximable S (fun _ => c) := of_entire (differentiable_const _)

lemma mono (hf : Approximable S f) (h : U ⊆ S) : Approximable U f := by
  intro ε hε
  obtain ⟨g,hg,he⟩ := hf ε hε
  exact ⟨g,hg,fun _ hz => he _ (h hz)⟩

lemma congr (hf : Approximable S f) (h : EqOn f g S) : Approximable S g := by
  intro ε hε
  obtain ⟨v,hv,he⟩ := hf ε hε
  exact ⟨v,hv,fun z hz => by rw [← h hz]; exact he z hz⟩

lemma uniform (hf : Approximable S f) :
    ∃ v : ℝ → ℂ → ℂ, (∀ t, Differentiable ℂ (v t)) ∧
      TendstoUniformlyOn v f (𝓝[>] (0:ℝ)) S := by
  have h (t : ℝ) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (0 < t → ∀ z ∈ S, ‖f z-g z‖ ≤ t) := by
    by_cases ht : 0 < t
    · obtain ⟨g,hg,h⟩ := hf t ht
      exact ⟨g,hg,fun _ => h⟩
    · exact ⟨fun _ => 0,differentiable_const _,fun h => (ht h).elim⟩
  choose v hv h using h
  refine ⟨v,hv,Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hε)] with t ht hu z hz
  rw [dist_eq_norm]
  exact (h t ht z hz).trans_lt hu

lemma continuousOn (hf : Approximable S f) : ContinuousOn f S := by
  obtain ⟨v,hv,h⟩ := hf.uniform
  exact h.continuousOn (Eventually.of_forall (fun t => (hv t).continuous.continuousOn)).frequently

lemma analytic (hf : Approximable S f) (hU : IsOpen U) (h : U ⊆ S) :
    AnalyticOnNhd ℂ f U := by
  obtain ⟨v,hv,hu⟩ := hf.uniform
  exact ((hu.mono h).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun t => (hv t).differentiableOn) hU).analyticOnNhd hU

lemma limit {ι : Type*} {l : Filter ι} [l.NeBot] {v : ι → ℂ → ℂ}
    (h : TendstoUniformlyOn v f l S) (hv : ∀ᶠ t in l, Approximable S (v t)) :
    Approximable S f := by
  intro ε hε
  obtain ⟨t,ht,ht'⟩ := (hv.and (Metric.tendstoUniformlyOn_iff.mp h _ (half_pos hε))).exists
  obtain ⟨g,hg,hu⟩ := ht _ (half_pos hε)
  refine ⟨g,hg,fun z hz => ?_⟩
  have hh := ht' z hz
  rw [dist_eq_norm] at hh
  exact (norm_sub_le_norm_sub_add_norm_sub _ (v t z) _).trans
    ((add_le_add hh.le (hu z hz)).trans_eq (add_halves _))

lemma add (hf : Approximable S f) (hg : Approximable S g) :
    Approximable S (fun z => f z+g z) := by
  intro ε hε
  obtain ⟨u,hu,ht⟩ := hf _ (half_pos hε)
  obtain ⟨v,hv,hs⟩ := hg _ (half_pos hε)
  refine ⟨fun z => u z+v z,hu.add hv,fun z hz => ?_⟩
  rw [add_sub_add_comm]
  exact (norm_add_le_of_le (ht z hz) (hs z hz)).trans_eq (add_halves _)

lemma mul (hf : Approximable S f) (hg : Approximable S g) (hS : IsCompact S) :
    Approximable S (fun z => f z*g z) := by
  intro ε hε
  obtain ⟨M,hm⟩ := hS.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨u,hu,ht⟩ := hf (ε/2/(1+|M|)) (by positivity)
  obtain ⟨N,hn⟩ := hS.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨v,hv,hs⟩ := hg (ε/2/(1+|N|)) (by positivity)
  refine ⟨fun z => u z*v z,hu.mul hv,fun z hz => ?_⟩
  have h₁ : ‖(f z-u z)*g z‖ ≤ ε/2 := by
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left ((hm z hz).trans (by linarith [le_abs_self M] :
      M ≤ 1+|M|)) (norm_nonneg _)).trans
    exact (le_div_iff₀ (by positivity : 0 < 1+|M|)).mp (ht z hz)
  have h₂ : ‖u z*(g z-v z)‖ ≤ ε/2 := by
    rw [norm_mul,mul_comm]
    apply (mul_le_mul_of_nonneg_left ((hn z hz).trans (by linarith [le_abs_self N] :
      N ≤ 1+|N|)) (norm_nonneg _)).trans
    exact (le_div_iff₀ (by positivity : 0 < 1+|N|)).mp (hs z hz)
  rw [show f z*g z-u z*v z=(f z-u z)*g z+u z*(g z-v z) by ring]
  exact (norm_add_le_of_le h₁ h₂).trans_eq (add_halves _)

lemma reflect (hf : Approximable S f) (hs : ∀ z ∈ S, conj z ∈ S) :
    Approximable S (fun z => conj (f (conj z))) := by
  intro ε hε
  obtain ⟨u,hu,ht⟩ := hf ε hε
  refine ⟨conj ∘ u ∘ conj,fun z => ?_,fun z hz => ?_⟩
  · simpa only [starRingEnd_apply,star_star] using (hu (conj z)).conj_conj
  · simpa only [Function.comp_apply,← map_sub,RCLike.norm_conj] using ht _ (hs z hz)

lemma sum {ι : Type*} {v : ι → ℂ → ℂ} (I : Finset ι) (h : ∀ i ∈ I, Approximable S (v i)) :
    Approximable S (fun z => ∑ i ∈ I, v i z) := by
  induction I using Finset.induction_on with
  | empty => simpa using (const (S := S) 0)
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma tsum {ι : Type*} {v : ι → ℂ → ℂ} {u : ι → ℝ} (hu : Summable u)
    (h : ∀ i, Approximable S (v i)) (hm : ∀ i, ∀ z ∈ S, ‖v i z‖ ≤ u i) :
    Approximable S (fun z => ∑' i, v i z) :=
  limit (tendstoUniformlyOn_tsum hu hm) (Eventually.of_forall fun I => sum I fun i _ => h i)

end Approximable
end DelayedHopf
