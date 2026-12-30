module

public import HopfSolutions.Proof.InvertDetect

/-! Uniform strict monotonicity and local comparison for the corrected mass. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Invert

open Peak Spatial
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {d : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : ℝ → ℝ} {S : Set ℝ}

def speed (a : Data) (k : ℝ) := min (a.p/4*k) (a.p/4/(factor a)^6)

lemma speed_pos (ha : a.Valid) (hk : 0 < k) : 0 < speed a k := by
  have h₀ := ha.p_pos
  unfold speed factor
  positivity

lemma Control.diff (q : Control a b η χ u F e K ε h) :
    DifferentiableAt ℝ (mass a b η χ u e F) h := by
  obtain ⟨v,hv,_⟩ := q.slope
  exact hv.differentiableAt

lemma rate (ha : a.Valid) (he : 0 < η) (hg : k*η ≤ D) (hK : K*η ≤ a.p/4*k)
    (hw : a.p/2*D/η-K*η ≤ w) :
    a.p/4*k ≤ a.p/4*D/η ∧ a.p/4*D/η ≤ w := by
  have hh : a.p/4*k ≤ a.p/4*D/η := by
    rw [le_div_iff₀ he,mul_assoc]
    exact mul_le_mul_of_nonneg_left hg (by linarith [ha.p_pos])
  rw [show a.p/2*D/η = 2*(a.p/4*D/η) by ring] at hw
  exact ⟨hh,by linarith only [hh,hK,hw]⟩

lemma steep (ha : a.Valid) (he : 0 < η) (hl : 0 < r) (hk : 0 < k)
    (hK : K*η ≤ a.p/4*k)
    (hg : ∀ h ∈ Icc r h₁, k*η ≤ (average a b η χ u) h)
    (hc : ∀ h ∈ Icc 0 h₁, Control a b η χ u F e K ε h) :
    Steep (mass a b η χ u e F) (average a b η χ u) r h₁ η (speed a k) k := by
  have hv (x) (hx : x ∈ Icc r h₁) := hc x ⟨hl.le.trans hx.1,hx.2⟩
  have hr (x) (hx : x ∈ Icc r h₁) :
      a.p/4*k ≤ a.p/4*average a b η χ u x/η ∧
      a.p/4*average a b η χ u x/η ≤ deriv (mass a b η χ u e F) x := by
    obtain ⟨w,hw,hd⟩ := (hv x hx).slope
    rw [← hw.deriv] at hd
    exact rate ha he (hg x hx) hK hd
  refine ⟨he,speed_pos ha hk,hk,hg,fun x hx => (hv x hx).diff,
    fun x hx => (min_le_left ..).trans ((hr x hx).1.trans (hr x hx).2),?_⟩
  intro x hx y hy hd
  have h₀ := avg_change ha he hd (hv x hx).response (hv y hy).response
  have h₁' := (div_le_iff₀' (by unfold factor; positivity : 0 < (factor a)^6)).mpr h₀
  refine le_trans (div_le_div_of_nonneg_right ?_ he.le) (hr y hy).2
  apply (mul_le_mul_of_nonneg_right (min_le_right ..)
    (average_nn (ha.plateau_pos he) b χ u x)).trans
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h₁' (by linarith only [ha.p_pos])

end Invert
end DelayedHopf
