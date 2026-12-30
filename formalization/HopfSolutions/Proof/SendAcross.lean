module

public import HopfSolutions.Proof.SendLine

/-! Independence of the outgoing limit from the line of approach. -/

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

variable {G G' : ℂ → ℂ}

lemma across_D (x y : ℝ) : HasDerivAt (fun u => vertical u y) 1 x := by
  simpa only [Complex.ofReal_one,vertical] using
    (hasDerivAt_id' x).ofReal_comp.add_const (Complex.I*y)

lemma Control.across (h : Control b D G G') (hx : b.Kstar ≤ x) (hy : 1 ≤ y) :
    ‖G (vertical x y)-G (vertical b.Kstar y)‖ ≤
      Real.exp x*D*density y*‖x-b.Kstar‖ := by
  have hf : MapsTo (fun u => vertical u y) (Icc b.Kstar x) (half b) :=
    fun _ hu => vert_mem hu.1 y
  have hd : ∀ u ∈ Icc b.Kstar x, HasDerivWithinAt (fun w => G (vertical w y))
      (G' (vertical u y)) (Icc b.Kstar x) u := by
    intro u hu
    simpa only [mul_one,Function.comp_def] using
      (h.diff _ (hf hu)).comp u (across_D u y).hasDerivWithinAt hf
  have he : ∀ u ∈ Icc b.Kstar x, ‖G' (vertical u y)‖ ≤ Real.exp x*D*density y := by
    intro u hu
    have hp := h.pos
    refine (h.bound _ (hf hu)).trans ?_
    rw [vert_re]
    apply (mul_le_mul_of_nonneg_left (density_anti hy (vert_ge u y))
      (show 0 ≤ Real.exp u*D by positivity)).trans
    have hl := Real.log_nonneg hy
    have ht := zero_lt_one.trans_le hy
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu.2) hp.le)
      (by unfold density; positivity)
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd he (convex_Icc _ _)
    (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx)

lemma Control.all_lines (h : Control b D G G') :
    ∃ c : ℂ, ∀ x ≥ b.Kstar, Tendsto (G ∘ vertical x) atTop (𝓝 c) ∧
      ∀ y ≥ 1, ‖G (vertical x y)-c‖ ≤ Real.exp x*D*primitive y := by
  obtain ⟨c,hc,_⟩ := h.vertical_limit le_rfl
  refine ⟨c,fun x hx => ?_⟩
  obtain ⟨d,hd,he⟩ := h.vertical_limit hx
  have ht : Tendsto (fun y => Real.exp x*D*density y*‖x-b.Kstar‖) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      ((density_limit.const_mul (Real.exp x*D)).mul_const ‖x-b.Kstar‖)
  have hu : ‖d-c‖ ≤ 0 := le_of_tendsto_of_tendsto (hd.sub hc).norm ht
    ((eventually_ge_atTop (1:ℝ)).mono fun _ hy => h.across hx hy)
  rw [← sub_eq_zero.mp (norm_le_zero_iff.mp hu)]
  exact ⟨hd,he⟩

end Emission
end DelayedHopf
