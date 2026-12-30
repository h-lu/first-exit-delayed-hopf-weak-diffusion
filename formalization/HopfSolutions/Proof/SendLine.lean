module

public import HopfSolutions.Proof.SendMajorant

/-! Uniform derivative control on the half-plane and restriction to a full vertical line. -/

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

@[simp] lemma vert_re (x y : ℝ) : (vertical x y).re = x := by simp [vertical]
@[simp] lemma vert_im (x y : ℝ) : (vertical x y).im = y := by simp [vertical]
lemma vert_ge (x y : ℝ) : y ≤ ‖vertical x y‖ :=
  (vert_im x y).symm.trans_le (Complex.im_le_norm _)

lemma vert_mem (hx : b.Kstar ≤ x) (y : ℝ) : vertical x y ∈ half b := by
  simpa only [half,mem_ofPred_eq,vert_re] using hx

lemma vert_D (x y : ℝ) : HasDerivAt (vertical x) Complex.I y := by
  unfold vertical
  simpa only [Complex.ofReal_one,mul_one] using
    (((hasDerivAt_id' y).ofReal_comp.const_mul Complex.I).const_add (x:ℂ))

structure Control (b : Setup) (D : ℝ) (G G' : ℂ → ℂ) : Prop where
  pos : 0 < D
  diff : ∀ z ∈ half b, HasDerivWithinAt G (G' z) (half b) z
  bound : ∀ z ∈ half b, ‖G' z‖ ≤ Real.exp z.re*D*density ‖z‖

lemma Settles.control [l.NeBot] (h : Settles a b ω l Y) (cfg : Configuration d₀ b B) :
    ∃ D : ℝ, Control b D (corrected a Y) (fun z => -(gauge z * rest0 a Y z)) := by
  obtain ⟨K,hK,hh⟩ := shapes cfg.fit.room (h.bounds cfg)
  refine ⟨charge a Y K,charge_pos a Y hK,fun z hz => h.corrected_D cfg hz,?_⟩
  intro z hz
  rw [density,← mul_div_assoc]
  exact (hh z hz).rate

variable {G G' : ℂ → ℂ}

lemma Control.vertical_limit (h : Control b D G G') (hx : b.Kstar ≤ x) :
    ∃ c : ℂ, Tendsto (G ∘ vertical x) atTop (𝓝 c) ∧
      ∀ y ≥ 1, ‖G (vertical x y)-c‖ ≤ Real.exp x*D*primitive y := by
  have hp := h.pos
  apply tail_limit (g' := fun y => Complex.I • G' (vertical x y)) (by positivity)
  · exact fun y => (h.diff _ (vert_mem hx y)).scomp_hasDerivAt y (vert_D x y) (vert_mem hx)
  intro y hy
  rw [norm_smul,Complex.norm_I,one_mul]
  apply (h.bound _ (vert_mem hx y)).trans
  rw [vert_re]
  exact mul_le_mul_of_nonneg_left (density_anti hy (vert_ge ..)) (by positivity)

end Emission
end DelayedHopf
