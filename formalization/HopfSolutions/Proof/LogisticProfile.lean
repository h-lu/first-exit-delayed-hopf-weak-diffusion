module

public import HopfSolutions.Proof.LogisticCurve
public import HopfSolutions.Proof.TransferClock

/-! Rewriting the frozen profile in terms of its unsaturated amplitude. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Logistic

variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p P ρ s t y z x r l M D w : ℝ}
variable {X : Space} {u : Trajectory} {e : Extraction} {d : ℕ} {V : Variations}

def slope (a : Data) (η h : ℝ) (X : Space) := Real.exp (a.p*((h-gap a η X)/η))
def raw (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (e : Extraction) (h : ℝ)
    (X : Space) := amplitude a b η χ u e X * slope a η h X
def score (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (e : Extraction)
    (X : Space) := Real.exp (-a.p*gap a η X/η) * amplitude a b η χ u e X

lemma amplitude_nn (a b η χ u e X) : 0 ≤ amplitude a b η χ u e X :=
  mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

lemma raw_nn (a b η χ u e h X) : 0 ≤ raw a b η χ u e h X :=
  mul_nonneg (amplitude_nn ..) (Real.exp_pos _).le

lemma score_nn (a b η χ u e X) : 0 ≤ score a b η χ u e X :=
  mul_nonneg (Real.exp_pos _).le (amplitude_nn ..)

lemma raw_eq (a b η χ u e h X) :
    raw a b η χ u e h X = score a b η χ u e X * Real.exp (a.p*(h/η)) := by
  rw [raw,slope,score,mul_comm (Real.exp _),mul_assoc,← Real.exp_add]
  congr 2
  ring

lemma profile_eq (hp : 0 < plateau a η) (hx : X ∈ sublevel a η b.g₀) (χ u e h) :
    profile a b η χ u e h X = curve (plateau a η) (raw a b η χ u e h X) := by
  by_cases hq : amplitude a b η χ u e X = 0
  · simp [profile,raw,hq]
  simp only [profile,if_pos (And.intro hx hq),raw,slope]
  rw [curve_inv hp (mul_ne_zero hq (Real.exp_pos _).ne'),mul_pow,mul_inv,← Real.exp_nat_mul,
    ← Real.exp_neg]
  push_cast
  congr 4
  ring

lemma outside (hx : X ∉ sublevel a η b.g₀) (χ u e h) : profile a b η χ u e h X = 0 := by
  simp [profile,hx]

lemma mem (hp : 0 < plateau a η) (b χ u e h X) :
    profile a b η χ u e h X ∈ Ico 0 (plateau a η) := by
  by_cases hx : X ∈ sublevel a η b.g₀
  · rw [profile_eq hp hx]
    exact ⟨curve_nn hp _,curve_upper hp _⟩
  rw [outside hx]
  exact ⟨le_rfl,hp⟩

lemma sensitivity_eq (a b η χ u h X) :
    sensitivity a b η χ u h X =
      weight (plateau a η) (profile a b η χ u .mixed h X) := rfl

lemma sensitivity_mem (hp : 0 < plateau a η) (b χ u h X) :
    sensitivity a b η χ u h X ∈ Icc 0 (profile a b η χ u .mixed h X) := by
  have hm := mem hp b χ u .mixed h X
  exact ⟨weight_nn hp ⟨hm.1,hm.2.le⟩,weight_le hp hm.1⟩

def seed (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (X : Space) :=
  η^(8/3:ℝ)*‖(signal a b η χ u X).1‖

lemma raw_elapsed (ha : a.Valid) (he : 0 < η) (b χ u h X) :
    raw a b η χ u .mixed h X =
      seed a b η χ u X * Real.exp (a.p * Transfer.elapsed a b η χ h X) := by
  rw [seed,mul_right_comm,Transfer.exponential ha he,raw,slope,amplitude]
  ring

end Logistic
end DelayedHopf
