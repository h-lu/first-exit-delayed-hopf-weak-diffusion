module

public import HopfSolutions.Proof.CompareVelocity

/-! Uniform real-solution estimates transferred to every mild representative. -/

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

structure Solution (a : Data) (η χ K H : ℝ) (u₀ : Trajectory) : Prop where
  physical : Physical a η (-beta χ) u₀
  bounded : ∀ s ∈ a.window, ‖u₀ s‖ ≤ K
  finite : ∃ A, ∀ s ∈ Ioo (-a.T) (a.p+1), ‖deriv u₀ s‖ ≤ A
  local_grad : ∀ X, ∀ s ∈ Ioo (-a.T) (a.p+1), ∀ r ∈ Icc 0 period,
    half (η^2) r (grad (η^2) (lift X u₀ s)) ≤ H

open Heat in
theorem solutions (ha : a.Valid) (χ₀ : ℝ) :
    ∃ K H : ℝ, 1 ≤ K ∧ 0 < H ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ →
      ∀ v, Mild a η (-beta χ) v → Solution a η χ K H v := by
  obtain ⟨K,M,γ,C,h⟩ := DampingEnergy.bound ha χ₀
  have hk := zero_lt_one.trans_le h.1
  have hg := h.2.2.1
  have hc := h.2.2.2.1
  refine ⟨K,4*C/γ,h.1,by positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with η he χ hχ v hv
  obtain ⟨u,hu,_⟩ := cut_solve ha he.1 (-beta χ) hk
  obtain ⟨w,hw⟩ := hu.strong he.1 hk
  have hb := below h he.1 he.2 hχ hw
  have hp := hw.physical (fun s hs => (hb s hs).le)
  have eq := unique ha he.1 hv (hp.toMild ha he.1)
  refine ⟨((wellPosed ha he.1 hp).2.1 v).mp hv,fun s hs => ?_,?_,?_⟩
  · rw [eq hs]; exact (hb s hs).le
  · obtain ⟨A,hA⟩ := velocity he.1 hk hu
    exact ⟨A,fun s hs => by
      rw [(eq.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2)).deriv_eq]
      exact hA s hs⟩
  intro X s hs r hr
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective X
  have hs' := mem_Icc_of_Ioo hs
  have e : lift (x:Space) v s = lift (x:Space) u s := by rw [lift_eq,lift_eq,eq hs']
  obtain ⟨_,_,_,_,_,hd,_⟩ := hw.pde s hs (hb s hs').le
  rw [e,grad_eq hd,le_div_iff₀ hg,mul_comm]
  refine (half_level hg hr (η^2) x (u s) _).trans ?_
  have hm := pre_bound h he.1 he.2 hχ hw hs
    (fun t ht => hb t ⟨ht.1.le,(ht.2.trans hs.2).le⟩) x
  linarith only [hm,mul_le_mul_of_nonneg_right (pow_le_one₀ he.1.le he.2 (n := 2)) hc.le]

end LocalPDE
end DelayedHopf
