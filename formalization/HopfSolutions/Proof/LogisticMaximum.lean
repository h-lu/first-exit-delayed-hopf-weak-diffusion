module

public import HopfSolutions.Proof.LogisticProfile
public import HopfSolutions.Proof.FactorAttain

/-! The exact maximum including the detuning in the plateau. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Logistic

variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p P ρ s t y z x r l M D w : ℝ}
variable {X : Space} {u : Trajectory} {e : Extraction} {d : ℕ} {V : Variations}

def top (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (e : Extraction) (h : ℝ) :=
  ((plateau a η)⁻¹ + Real.exp (-2*a.p*(h/η-mEta a b η χ u e)))⁻¹

lemma qexp (ha : a.Valid) (hq : 0 < qStar a b η χ u e) :
    Real.exp (-a.p*mEta a b η χ u e) = qStar a b η χ u e := by
  have hp := ha.p_pos
  rw [mEta,show -a.p*(-Real.log (qStar a b η χ u e)/a.p) =
    Real.log (qStar a b η χ u e) by field_simp,Real.exp_log hq]

lemma top_eq (ha : a.Valid) (he : 0 < η) (hq : 0 < qStar a b η χ u e) (h) :
    top a b η χ u e h =
      curve (plateau a η) (qStar a b η χ u e*Real.exp (a.p*(h/η))) := by
  rw [top,curve_inv (ha.plateau_pos he) (mul_pos hq (Real.exp_pos _)).ne',
    ← qexp ha hq,← Real.exp_add,← Real.exp_nat_mul,← Real.exp_neg]
  push_cast
  congr 3
  ring

lemma maximum (ha : a.Valid) (he : 0 < η) (hm : Factor.Maximum a b η χ u e)
    (hq : 0 < qStar a b η χ u e) (h) :
    IsGreatest (Set.range (profile a b η χ u e h)) (top a b η χ u e h) := by
  have hp := ha.plateau_pos he
  rw [top_eq ha he hq]
  constructor
  · obtain ⟨X,hx,hX⟩ := hm.1
    refine ⟨X,?_⟩
    rw [profile_eq hp hx,raw_eq,score]
    dsimp only at hX
    rw [hX]
  · rintro _ ⟨X,rfl⟩
    by_cases hx : X ∈ sublevel a η b.g₀
    · rw [profile_eq hp hx,raw_eq]
      exact curve_mono hp (mul_nonneg (score_nn ..) (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_right (hm.2 ⟨X,hx,rfl⟩) (Real.exp_pos _).le)
    rw [outside hx]
    exact curve_nn hp _

lemma early (ha : a.Valid) (he : 0 < η) (hx : X ∈ sublevel a η b.g₀)
    (hK : ‖(signal a b η χ u X).1‖ ≤ K)
    (hs : sc a η χ + η^3*h ≤ fromVertex a b η χ X 0) :
    profile a b η χ u .mixed h X ≤ K^2*η^(16/3:ℝ) := by
  have ht : Transfer.elapsed a b η χ h X ≤ 0 := by
    rw [fromVertex,mul_zero,add_zero] at hs
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (by unfold eps; positivity)
  rw [profile_eq (ha.plateau_pos he) hx]
  apply (curve_le (ha.plateau_pos he) _).trans
  have hr := raw_nn a b η χ u .mixed h X
  have hl : raw a b η χ u .mixed h X ≤ K*η^(8/3:ℝ) := by
    rw [raw_elapsed ha he,seed,mul_comm K]
    apply le_trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha.p_pos.le ht)))
    exact mul_le_mul_of_nonneg_left hK (by positivity)
  have hh := pow_le_pow_left₀ hr hl 2
  rw [mul_pow,← Real.rpow_mul_natCast he.le,show (8/3:ℝ)*(2:ℕ) = 16/3 by norm_num] at hh
  exact hh

end Logistic
end DelayedHopf
