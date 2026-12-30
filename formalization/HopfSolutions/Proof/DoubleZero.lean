module

public import HopfSolutions.Proof.ThetaLaw
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-! A double zero propagates to all its lattice translates and cancels the double poles of ℘. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Theta

variable {τ b : ℂ} {f : ℂ → ℂ}

def periods (τ : ℂ) (h : 0 < τ.im) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := by
    apply LinearIndependent.pair_iff.mpr
    intro s t he
    simp only [Complex.real_smul] at he
    have ht := congrArg Complex.im he
    simp at ht
    have ht' : t = 0 := ht.resolve_right h.ne'
    simp [ht'] at he
    exact ⟨he,ht'⟩

def Double (f : ℂ → ℂ) (z : ℂ) : Prop := f z = 0 ∧ deriv f z = 0

lemma translate {c : ℂ} {G : ℂ → ℂ} (hd : Differentiable ℂ f) (hg : Differentiable ℂ G)
    (hn : ∀ z, G z ≠ 0) (he : ∀ z, f (z+c) = G z * f z) :
    Function.Periodic (Double f) c := by
  intro z
  have h := ((hd (z+c)).hasDerivAt.comp_add_const z c)
  simp_rw [he] at h
  have hs := h.unique ((hg z).hasDerivAt.mul (hd z).hasDerivAt)
  apply propext
  simp only [Double,he,hs,mul_eq_zero,hn,false_or]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨h1,by simpa [h1,hn] using h2⟩
  · rintro ⟨h1,h2⟩
    exact ⟨h1,by simp [h1,h2]⟩

lemma propagated (hf : Law τ b f) (h : 0 < τ.im) (hd : Double f 0)
    (z : ℂ) (hz : z ∈ (periods τ h).lattice) : Double f z := by
  have h1 : Function.Periodic (Double f) 1 :=
    translate hf.diff (G := fun _ => 1) (by fun_prop) (fun _ => one_ne_zero)
      (by intro z; rw [hf.period,one_mul])
  have h2 : Function.Periodic (Double f) τ :=
    translate hf.diff (G := mult τ b) (by unfold mult; fun_prop) (fun _ => Complex.exp_ne_zero _)
      hf.shift
  obtain ⟨m,n,rfl⟩ := PeriodPair.mem_lattice.mp hz
  change Double f (m*(1:ℂ)+n*τ)
  simpa [zsmul_eq_mul] using Eq.mp ((h1.zsmul m).add_period (h2.zsmul n) 0).symm hd

lemma factor (hf : Differentiable ℂ f) {z : ℂ} (hd : Double f z) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ ∀ w, f w = (w-z)^2 * g w := by
  refine ⟨dslope (dslope f z) z,((hf.analyticAt z).dslope z).dslope z,?_⟩
  intro w
  have h₁ := sub_smul_dslope f z w
  have h₂ := sub_smul_dslope (dslope f z) z w
  rw [smul_eq_mul,hd.1,sub_zero] at h₁
  rw [smul_eq_mul,dslope_same,hd.2,sub_zero] at h₂
  rw [← h₁,← h₂,sq,mul_assoc]

def Removable (F : ℂ → ℂ) : Prop :=
  ∀ z, ∃ G, AnalyticAt ℂ G z ∧ F =ᶠ[𝓝[≠] z] G

def regular (F : ℂ → ℂ) (z : ℂ) := Filter.limUnder (𝓝[≠] z) F

lemma Removable.tends (hf : Removable f) (z : ℂ) :
    Tendsto f (𝓝[≠] z) (𝓝 (regular f z)) := by
  obtain ⟨g,hg,he⟩ := hf z
  have hl := (hg.continuousAt.continuousWithinAt (s := {z}ᶜ)).tendsto.congr' he.symm
  rw [regular,hl.limUnder_eq]
  exact hl

lemma Removable.diff (hf : Removable f) : Differentiable ℂ (regular f) := by
  intro z
  obtain ⟨g,hg,he⟩ := hf z
  have hs : regular f =ᶠ[𝓝 z] g := by
    rw [eventuallyEq_iff_exists_mem] at he
    obtain ⟨s,hs,he⟩ := he
    obtain ⟨t,ht,hh⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hs
    filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr ht),
      hg.eventually_analyticAt] with w hw hgw
    have h' : f =ᶠ[𝓝[≠] w] g := by
      by_cases h : w = z
      · subst w
        exact eventually_of_mem hs he
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hw),
        mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds h)] with u hu hu'
      exact he (hh ⟨interior_subset hu,hu'⟩)
    exact (tendsto_nhds_unique (hf.tends w)
      (hgw.continuousAt.continuousWithinAt.tendsto.congr' h'.symm))
  exact (hg.congr hs.symm).differentiableAt

lemma removable_mul (hf : Law τ b f) (h : 0 < τ.im) (hd : Double f 0) :
    Removable (fun z => f z * (periods τ h).weierstrassP z) := by
  let L := periods τ h
  intro z
  by_cases hz : z ∈ L.lattice
  · obtain ⟨g,hg,he⟩ := factor hf.diff (propagated hf h hd z hz)
    refine ⟨fun w => g w * ((w-z)^2 * L.weierstrassPExcept z w + 1 - (w-z)^2 / z^2),?_,?_⟩
    · have ha := L.analyticAt_weierstrassPExcept z
      simp only [div_eq_mul_inv]
      fun_prop
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hn : w ≠ z := hw
    have hh := L.ite_eq_one_sub_sq_mul_weierstrassP z hz w
    rw [ite_eq_right hn] at hh
    rw [he,← hh]
    change _ * L.weierstrassP w = _
    ring
  · exact ⟨_,(hf.diff.analyticAt z).mul (L.analyticOnNhd_weierstrassP z hz),EventuallyEq.rfl⟩

end Theta
end DelayedHopf
