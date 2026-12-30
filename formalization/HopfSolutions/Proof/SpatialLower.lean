module

public import HopfSolutions.Proof.SpatialArc

/-! A linear lower bound in the sweep parameter for the averaged sensitivity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spatial

open Peak
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {j n : ℤ} {d m : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : Space → ℝ} {S : Set Space}

lemma arc_integral (hi : Integrable f dx) (hm : Measurable f)
    (hf : ∀ X, 0 ≤ f X) (hk : 0 < k) (hx : ∀ y ∈ Ioc x (x+η/2), k ≤ f y)
    (he : η/2 ≤ 2*π) :
    k/(4*π)*η ≤ ∫ X, f X ∂dx := by
  let S := {X : Space | k ≤ f X}
  have hs : MeasurableSet S := measurableSet_le measurable_const hm
  have hv := Clock.arc_lower hs he hx
  have hg : onSet S k ≤ f := by
    intro X
    by_cases hx : X ∈ S
    · rw [onSet_mem hx]; exact hx
    rw [onSet_out hx]; exact hf X
  have ht := integral_mono (onSet_int hs k) hi hg
  rw [onSet_val hs] at ht
  apply le_trans _ ht
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hv hk.le]

theorem lower (ha : a.Valid) (hl : Lattice a b.g₀) (ho : OrderWith a b χ₀ d J)
    (hp : Partition a b χ₀ h₁ J) (hw : PeakWindow a b χ₀)
    (hs : TwoScales a b χ₀ d J V) (hr : Reach a b h₁)
    (hg : Uniform a χ₀ (Readable a b)) :
    Lower a b χ₀ h₁ := by
  intro r hr'
  obtain ⟨k,K,hk,_,hh⟩ := arc ha hl ho hp hw hs hr hr'
  have h₀ := floor_pos ha hk K
  refine ⟨floorValue a k K/(4*π),by positivity,?_⟩
  filter_upwards [hh,hg,eta_small,(Logistic.plateau_tendsto a).eventually_le_const
    (ha.p_lt_one.trans_le one_le_two),eta_tendsto.eventually_le_const
      (by positivity : (0:ℝ) < 4*π)] with η h₁' h₂ he h₃ h₄ χ hc u hu t ht
  have hp' := ha.plateau_pos he.1
  obtain ⟨x,hx⟩ := h₁' _ hc _ hu t ht
  have hR := h₂ _ hc _ hu
  have hm := hR .mixed t
  refine arc_integral (hR.integrable_response hp' .mixed t)
    (hm.mul (measurable_const.sub (hm.div_const _)))
    (fun X => (Logistic.sensitivity_mem hp' b χ u t X).1) h₀ (x := x) ?_ (by linarith)
  exact fun y hy => weight_floor ha he.1 h₃ hk (hx _ hy).1 (hx _ hy).2

end Spatial
end DelayedHopf
