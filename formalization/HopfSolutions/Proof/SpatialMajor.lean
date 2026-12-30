module

public import HopfSolutions.Proof.SpatialCombine

/-! Exact integral of the majorant and restoration of the oscillatory term. -/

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

lemma major (ha : a.Valid) (hi : Integrable ((sensitivity a b η χ u) h) dx) (hm : MeasurableSet (omitted η (J η χ u))) (C ε K M D) :
    Integrable (majorant a b η χ u J h C ε K M D) dx ∧
    (∫ X, majorant a b η χ u J h C ε K M D X ∂dx) =
      ε*(∫ X, (sensitivity a b η χ u) h X ∂dx)+(ε*η+K*η^2)+M*η*dx.real (Clock.strip a η h (cut C η))+D*dx.real (omitted η (J η χ u)) := by
  have hs := Geometry.strip_meas ha η h (cut C η)
  have hf := hi.const_mul ε
  have hg := integrable_const (μ := dx) (ε*η+K*η^2)
  have hh := onSet_int hs (M*η)
  have hj := onSet_int hm D
  have hz := ((hf.add hg).add hh).add hj
  refine ⟨hz,?_⟩
  change (∫ X, ((fun X => ε*(sensitivity a b η χ u) h X) + (fun _ => ε*η+K*η^2) +
    onSet (Clock.strip a η h (cut C η)) (M*η) + onSet (omitted η (J η χ u)) D : Space → ℝ) X ∂dx) = _
  rw [integral_add' ((hf.add hg).add hh) hj,integral_add' (hf.add hg) hh,
    integral_add' hf hg,onSet_val hm,onSet_val hs,integral_const_mul]
  simp

lemma restore (ha : a.Valid) (he : 0 < η) (hf : CarrierPair a η χ F)
    (hi : Integrable (corrected a b η χ u .mixed F h) dx)
    (hh : |∫ X, (exterior a η h (cross a η χ F h)) X ∂dx| ≤ r) (hg : Integrable g dx) (hw : ∀ X, |(discrepancy a b η χ u F h) X| ≤ g X) :
    |energy u ((stamp a η χ) h)-mass a b η χ u .mixed F h| ≤ (∫ X, g X ∂dx)+r*η := by
  have hc := exterior_int ha (η := η) (space_integrable (cross_cont hf h)) h
  have ht := norm_integral_le_of_norm_le (f := (discrepancy a b η χ u F h)) hg (Eventually.of_forall fun X => by
    rw [Real.norm_eq_abs]
    exact hw X)
  have hx := energy_int u ((stamp a η χ) h)
  rw [Real.norm_eq_abs] at ht
  unfold discrepancy at ht
  have hi' : Integrable (fun X => ‖u (stamp a η χ h) X‖^2-
      corrected a b η χ u .mixed F h X) dx := hx.sub hi
  rw [integral_sub hi' (hc.const_mul η),integral_sub hx hi,integral_const_mul] at ht
  have hh' : |η*(∫ X, (exterior a η h (cross a η χ F h)) X ∂dx)| ≤ r*η := by
    rw [abs_mul,abs_of_pos he,mul_comm]
    exact mul_le_mul_of_nonneg_right hh he.le
  unfold energy mass
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp ht).1,(abs_le.mp hh').1],
    by linarith only [(abs_le.mp ht).2,(abs_le.mp hh').2]⟩

end Spatial
end DelayedHopf
