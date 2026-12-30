module

public import HopfSolutions.Proof.SpatialGeometry

/-! Converting the half-plateau test into bounds on the unsaturated amplitude. -/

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

lemma large_raw (ha : a.Valid) (he : 0 < η) (hx : (x:Space) ∈ (sublevel a η b.g₀))
    (hh : a.p/2 ≤ (profile a b η χ u Extraction.mixed) h x) :
    √(a.p/2) ≤ Logistic.raw a b η χ u .mixed h x := by
  have hp := ha.plateau_pos he
  rw [Logistic.profile_eq hp hx] at hh
  exact (Real.sqrt_le_iff.mpr ⟨Logistic.raw_nn ..,hh.trans (Logistic.curve_le hp _)⟩)

lemma small_raw (ha : a.Valid) (he : 0 < η) (hx : (x:Space) ∈ (sublevel a η b.g₀))
    (hh : (profile a b η χ u Extraction.mixed) h x < a.p/2) :
    Logistic.raw a b η χ u .mixed h x ≤ √a.p := by
  let y := Logistic.raw a b η χ u .mixed h x
  have hp := ha.plateau_pos he
  rw [Logistic.profile_eq hp hx,Logistic.curve,div_lt_iff₀ (by positivity)] at hh
  have h₀ := ha.plateau_gt he
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt ha.p_pos.le]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh,mul_le_mul_of_nonneg_right h₀.le (sq_nonneg y)]

def High (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (J : Covers) (h : ℝ) :=
  {x : ℝ | (x:Space) ∉ (omitted η (J η χ u)) ∧ a.p/2 ≤ (profile a b η χ u Extraction.mixed) h x}

def Low (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (J : Covers) (h : ℝ) :=
  {x : ℝ | (x:Space) ∉ (omitted η (J η χ u)) ∧ (profile a b η χ u Extraction.mixed) h x < a.p/2}

def Boundary (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (J : Covers) (h R : ℝ) :=
  ∃ x ∈ High a b η χ u J h, (x:Space) ∈ sublevel a η (b.g₀/2) ∧
    ∃ y ∈ Low a b η χ u J h, |y-x| ≤ R*η

lemma Regions.high (hr : Regions a b η χ u J h₁ C K ε M) (ha : a.Valid)
    (he : 0 < η) (hh : h ≤ h₁) (hk : K*η^2 ≤ a.p/2)
    (hx : (x:Space) ∈ (sublevel a η (h-cut C η))) (hn : (x:Space) ∉ (omitted η (J η χ u))) :
    x ∈ High a b η χ u J h := by
  have hz := (hr.inside _ hh _ hx hn).2.1
  exact ⟨hn,by linarith only [ha.plateau_gt he,(abs_le.mp hz).2,hk]⟩

lemma Regions.low (hr : Regions a b η χ u J h₁ C K ε M) (ha : a.Valid)
    (hs : ∀ X ∈ (sublevel a η b.g₀), (stamp a η χ) h ≤ (fromVertex a b η χ X) 0 → (profile a b η χ u Extraction.mixed) h X ≤ H)
    (hH : H < a.p/2) (hx : (x:Space) ∉ (sublevel a η (h+cut C η))) :
    (profile a b η χ u Extraction.mixed) h x < a.p/2 := by
  by_cases hx' : (x:Space) ∈ (sublevel a η b.g₀)
  · exact (hs _ hx' (hr.before _ _ hx hx')).trans_lt hH
  rw [Logistic.outside hx']
  exact half_pos ha.p_pos

end Spatial
end DelayedHopf
