module

public import HopfSolutions.Proof.DoubleZero

/-! The Jacobi multiplier permits no double zero. After cancellation the product with ℘ would have to be proportional to the original function. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Theta

variable {τ b : ℂ} {f : ℂ → ℂ}

lemma regular_shift (hf : Removable f) {G : ℂ → ℂ} {c : ℂ} (hg : Continuous G)
    (he : ∀ z, f (z+c) = G z * f z) (z : ℂ) :
    regular f (z+c) = G z * regular f z := by
  have ht : Tendsto (fun w => w+c) (𝓝[≠] z) (𝓝[≠] (z+c)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuousAt_id.add_const c).continuousWithinAt.tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun h => hw (add_right_cancel h)
  exact tendsto_nhds_unique ((hf.tends _).comp ht)
    ((hg.continuousWithinAt.tendsto.mul (hf.tends z)).congr (fun w => (he w).symm))

lemma regular_law (hf : Law τ b f) (h : 0 < τ.im) (hd : Double f 0) :
    Law τ b (regular (fun z => f z * (periods τ h).weierstrassP z)) := by
  let L := periods τ h
  have hm := removable_mul hf h hd
  have hp (z : ℂ) : L.weierstrassP (z+1) = L.weierstrassP z :=
    L.weierstrassP_add_coe z ⟨1,L.ω₁_mem_lattice⟩
  have hs (z : ℂ) : L.weierstrassP (z+τ) = L.weierstrassP z :=
    L.weierstrassP_add_coe z ⟨τ,L.ω₂_mem_lattice⟩
  refine ⟨hm.diff,?_,?_⟩
  · intro z
    simpa only [one_mul] using regular_shift hm (c := 1) (G := fun _ => 1) continuous_const
      (fun w => by rw [hf.period,hp,one_mul]) z
  exact regular_shift hm (G := mult τ b) (by unfold mult; fun_prop)
    fun w => by rw [hf.shift,hs,mul_assoc]

lemma nonzero_near (hf : Differentiable ℂ f) (hn : ∃ z, f z ≠ 0) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := by
  rcases (hf.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with h|h
  · obtain ⟨w,hw⟩ := hn
    have he : f =ᶠ[𝓝 z] (fun _ => 0) := h
    exact (hw ((hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const isPreconnected_univ (mem_univ _) he (mem_univ w))).elim
  exact h

lemma limit_pole (L : PeriodPair) :
    Tendsto (fun z => z^2 * L.weierstrassP z) (𝓝[≠] 0) (𝓝 1) := by
  have h : Tendsto (fun z => z^2 * L.weierstrassPExcept 0 z + 1) (𝓝[≠] 0) (𝓝 1) := by
    have hi : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((hi.pow 2).mul (L.analyticAt_weierstrassPExcept 0).continuousAt.continuousWithinAt.tendsto).add_const (1:ℂ))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  simpa [show z ≠ 0 from hz] using
    (L.ite_eq_one_sub_sq_mul_weierstrassP 0 (Submodule.zero_mem _) z).symm

theorem no_double (hf : Law τ b f) (h : 0 < τ.im) (hn : ∃ z, f z ≠ 0) : ¬ Double f 0 := by
  intro hd
  let L := periods τ h
  obtain ⟨c,hc⟩ := proportional (regular_law hf h hd) hf hn
  have he : ∀ᶠ z in 𝓝[≠] (0:ℂ), L.weierstrassP z = c := by
    have hu := L.compl_lattice_sdiff_singleton_mem_nhds 0
    filter_upwards [nonzero_near hf.diff hn 0,mem_nhdsWithin_of_mem_nhds hu,
      self_mem_nhdsWithin] with z hz he hz'
    have hl : z ∉ L.lattice := fun h => he ⟨h,hz'⟩
    have ha := ((hf.diff.analyticAt z).mul (L.analyticOnNhd_weierstrassP z hl)).continuousAt
    have hh : regular (fun w => f w * L.weierstrassP w) z = f z * L.weierstrassP z :=
      (ha.continuousWithinAt (s := {z}ᶜ)).tendsto.limUnder_eq
    apply mul_left_cancel₀ hz
    exact hh.symm.trans ((hc z).trans (mul_comm _ _))
  have hl : Tendsto (fun z : ℂ => z^2*c) (𝓝[≠] 0) (𝓝 0) := by
    have hi : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hi.pow 2).mul_const c
  exact one_ne_zero (tendsto_nhds_unique (limit_pole L) (hl.congr'
    (he.mono fun z hz => by dsimp only; rw [hz])))

lemma nontrivial (h : 0 < τ.im) : ∃ z, jacobiTheta₂ z τ ≠ 0 := by
  by_contra! hn
  have hc (x : AddCircle (1:ℝ)) :
      HasSum (fun n : ℤ => fourier n x • jacobiTheta₂_term n 0 τ) (0:ℂ) := by
    obtain ⟨u,rfl⟩ := Quotient.exists_rep x
    change HasSum (fun n : ℤ => fourier n (u : AddCircle (1:ℝ)) • jacobiTheta₂_term n 0 τ) _
    have hs := hasSum_jacobiTheta₂_term (u:ℂ) h
    rw [hn] at hs
    refine hs.congr_fun ?_
    intro n
    rw [fourier_coe_apply,smul_eq_mul,Complex.ofReal_one,div_one,
      jacobiTheta₂_term,jacobiTheta₂_term,mul_zero,zero_add,← Complex.exp_add]
  have he := congrFun (fourierCoeff_eq_of_hasSum (f := fun _ : AddCircle (1:ℝ) => (0:ℂ)) hc) 0
  simp [fourierCoeff,jacobiTheta₂_term] at he

theorem simple (h : 0 < τ.im) {z : ℂ} (hz : jacobiTheta₂ z τ = 0) :
    deriv (fun u => jacobiTheta₂ u τ) z ≠ 0 := by
  obtain ⟨w,hw⟩ := nontrivial h
  have hn : ∃ u, jacobiTheta₂ (u+z) τ ≠ 0 := ⟨w-z,by rwa [sub_add_cancel]⟩
  intro hd
  apply no_double (theta_law h z) h hn
  refine ⟨by simpa using hz,?_⟩
  have hu := (differentiableAt_jacobiTheta₂_fst (0+z) h).hasDerivAt.comp_add_const 0 z
  exact hu.deriv.trans (by rwa [zero_add])

lemma half_period_zero (τ : ℂ) : jacobiTheta₂ ((τ+1)/2) τ = 0 := by
  let z := (τ+1)/2
  have h : -z + τ + 1 = z := by unfold z; ring
  have he : jacobiTheta₂ z τ = -jacobiTheta₂ z τ := by
    conv_lhs => rw [← h,jacobiTheta₂_add_left,jacobiTheta₂_add_left',jacobiTheta₂_neg_left]
    rw [show -π * Complex.I * (τ + 2 * -z) = π * Complex.I by unfold z; ring,
      Complex.exp_pi_mul_I,neg_one_mul]
  change jacobiTheta₂ z τ = 0
  linear_combination he / 2

end Theta
end DelayedHopf
