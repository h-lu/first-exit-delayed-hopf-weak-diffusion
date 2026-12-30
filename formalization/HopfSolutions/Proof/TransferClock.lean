module

public import HopfSolutions.Proof.SendSetup

/-! The fast growth clock and its exact exponential vertex factor. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Transfer

open Emission Completion

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s u L₀ M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample}

def elapsed (a : Data) (b : Setup) (η χ h : ℝ) (X : Space) :=
  (sc a η χ + η^3*h - slow a η (xf a b η χ (tx a η X))) / eps η

lemma elapsed_eq (ha : a.Valid) (he : 0 < η) (b : Setup) (χ h : ℝ) (X : Space) :
    elapsed a b η χ h X = 8*L η/(3*a.p) + b.Kstar/a.p + (h-gap a η X)/η := by
  have hp := ha.p_pos
  unfold elapsed sc sa slow xf shifted gap eps
  field_simp
  ring

lemma exponential (ha : a.Valid) (he : 0 < η) (b : Setup) (χ h : ℝ) (X : Space) :
    η^(8/3:ℝ)*Real.exp (a.p*elapsed a b η χ h X) =
      Real.exp b.Kstar * Real.exp (a.p*((h-gap a η X)/η)) := by
  have hp := ha.p_pos
  rw [elapsed_eq ha he,Real.rpow_def_of_pos he,← Real.exp_add,← Real.exp_add,
    L_eq]
  congr 1
  field_simp
  ring

theorem clock (ha : a.Valid) (b : Setup) (χ₀ : ℝ) : GrowthClock a b χ₀ := by
  filter_upwards [self_mem_nhdsWithin] with η he χ _ u _ X _ h
  refine ⟨elapsed_eq ha he b χ h X,?_⟩
  change η^(8/3:ℝ) * ‖(signal a b η χ u X).1‖ * Real.exp (a.p * elapsed a b η χ h X) =
    _ * Real.exp _
  rw [mul_right_comm,exponential ha he,amplitude]
  ring

end Transfer
end DelayedHopf
