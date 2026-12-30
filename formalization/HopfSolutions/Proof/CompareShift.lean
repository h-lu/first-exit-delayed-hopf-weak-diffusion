module

public import HopfSolutions.Proof.CompareResidual

/-! Uniform recentering inside the interval where a reconstruction is accurate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace LocalPDE

open DampingEnergy
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D M K L l r s t x y R H q h : ℝ}
variable {u v w g f : ℝ → ℂ} {P Q U V : ℝ → ℝ → ℂ} {X : Space} {u₀ : Trajectory}

def move (y : ℝ) (U : ℝ → ℝ → ℂ) := fun s x => U s (y+x)

lemma move_grad (δ y : ℝ) (U : ℝ → ℝ → ℂ) (s x : ℝ) :
    grad δ (move y U s) x = grad δ (U s) (y+x) := by
  unfold grad move
  rw [deriv_comp_const_add]

lemma move_in (hy : |y|+r ≤ R) (hx : x ∈ Icc (-r) r) : y+x ∈ Icc (-R) R :=
  abs_le.mp ((abs_add_le ..).trans ((add_le_add le_rfl (abs_le.mpr hx)).trans hy))

lemma Approx.move (p : Approx a η χ X l h R M ε u₀ U V) (hy : |y|+r ≤ R) :
    Approx a η χ (X+(y:Space)) l h r M ε u₀ (move y U) (move y V) := by
  obtain ⟨A,ha⟩ := p.finite
  have hc : Continuous (fun x : ℝ => y+x) := continuous_const.add continuous_id
  refine ⟨⟨fun s hs => (p.space s hs).comp hc,fun x hx => p.time _ (move_in hy hx),
    fun s hs => (p.smooth s hs).comp (contDiff_const.add contDiff_id),
    fun s hs => (p.slope s hs).comp hc,fun s hs x hx => p.deriv _ hs _ (move_in hy hx),
    fun s hs x hx => p.bound s hs _ (move_in hy hx),A,fun s hs x hx => ha _ hs _ (move_in hy hx)⟩,
    fun x hx => ?_,fun s hs x hx => ?_⟩
  · simpa only [lift,LocalPDE.move,AddCircle.coe_add,add_assoc] using p.initial _ (move_in hy hx)
  have e : iteratedDeriv 2 (LocalPDE.move y U s) =
      fun z => iteratedDeriv 2 (U s) (y+z) := iteratedDeriv_comp_const_add 2 (U s) y
  simpa only [defect,LocalPDE.move,e,AddCircle.coe_add,add_assoc]
    using p.equation s hs _ (move_in hy hx)

end LocalPDE
end DelayedHopf
