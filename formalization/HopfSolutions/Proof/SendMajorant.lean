module

public import HopfSolutions.Proof.SendPrimitive

/-! Vertical limit with a quantitative bound by real derivative comparison. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample} {ζ : ι → ℂ} {q : Bool}

variable {g g' : ℝ → ℂ}

lemma majorize (hD : 0 ≤ D) (hx : 1 ≤ x) (hy : x ≤ y)
    (hd : ∀ u, HasDerivAt g (g' u) u)
    (he : ∀ u ≥ 1, ‖g' u‖ ≤ D*density u) :
    ‖g y - g x‖ ≤ D*primitive x := by
  have hl : ∀ u ∈ Icc x y, HasDerivAt (fun w => D*primitive x-D*primitive w)
      (D*density u) u := by
    intro u hu
    simpa only [mul_neg,neg_neg] using
      ((primitive_D (zero_lt_one.trans_le (hx.trans hu.1))).const_mul D).const_sub (D*primitive x)
  have hm : ‖g y-g x‖ ≤ D*primitive x-D*primitive y :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun v => g v-g x) (f' := g') (B := fun w => D*primitive x-D*primitive w)
      (B' := fun u => D*density u) (a := x) (b := y)
      (fun u _ => ((hd u).sub_const _).continuousAt.continuousWithinAt)
      (fun u _ => ((hd u).sub_const _).hasDerivWithinAt) (by simp)
      (fun u hu => (hl u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hl u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
      (fun u hu => he u (hx.trans hu.1)) (right_mem_Icc.mpr hy)
  exact hm.trans (sub_le_self _ (mul_nonneg hD (primitive_nonneg (hx.trans hy))))

lemma tail_limit (hD : 0 ≤ D) (hd : ∀ u, HasDerivAt g (g' u) u)
    (he : ∀ u ≥ 1, ‖g' u‖ ≤ D*density u) :
    ∃ c : ℂ, Tendsto g atTop (𝓝 c) ∧ ∀ x ≥ 1, ‖g x-c‖ ≤ D*primitive x := by
  have hu : CauchySeq g := by
    refine Metric.cauchySeq_iff'.mpr ?_
    intro ε hε
    have hh : Tendsto (fun x => D*primitive x) atTop (𝓝 0) := by
      simpa only [mul_zero] using primitive_limit.const_mul D
    obtain ⟨x,hx,hk⟩ := ((eventually_ge_atTop (1:ℝ)).and (hh.eventually (gt_mem_nhds hε))).exists
    refine ⟨x,fun y hy => ?_⟩
    rw [dist_eq_norm]
    exact (majorize hD hx hy hd he).trans_lt hk
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨c,hc,fun x hx => ?_⟩
  rw [norm_sub_rev]
  exact le_of_tendsto (hc.sub_const (g x)).norm
    ((eventually_ge_atTop x).mono fun _ hy => majorize hD hx hy hd he)

end Emission
end DelayedHopf
