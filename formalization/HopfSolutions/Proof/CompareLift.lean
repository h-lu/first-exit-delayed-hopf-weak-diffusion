module

public import HopfSolutions.Proof.CompareSolution

/-! Translation of the physical equation to a real interval at an arbitrary center. -/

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

lemma inner_window (hw : Icc l h ⊆ a.window) : Ioo l h ⊆ Ioo (-a.T) (a.p+1) := by
  simpa only [Data.window,interior_Icc] using interior_mono hw

namespace Solution
variable (p : Solution a η χ K H u₀)
include p

lemma path (hw : Icc l h ⊆ a.window) (X : Space) (r : ℝ) :
    Path l h r K (lift X u₀) (lift X (deriv u₀)) := by
  obtain ⟨A,hA⟩ := p.finite
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective X
  refine ⟨fun s _ => ?_,fun x _ => ?_,fun s hs => ?_,fun s _ => ?_,fun s hs x _ => ?_,
    fun s hs x _ => ((u₀ s).norm_coe_le_norm _).trans (p.bounded s (hw hs)),
    A,fun s hs x _ => ((deriv u₀ s).norm_coe_le_norm _).trans (hA s (inner_window hw hs))⟩
  · rw [lift_eq]; exact shift_cont ..
  · exact (ContinuousMap.evalCLM ℝ (M := ℂ) ((y:Space)+(x:Space))).continuous.comp_continuousOn
      (p.physical.1.mono hw)
  · rw [lift_eq]
    exact (p.physical.2.2 s (inner_window hw hs)).1.comp
      (contDiff_const.add contDiff_id)
  · rw [lift_eq]; exact shift_cont ..
  obtain ⟨_,v,hv,_⟩ := p.physical.2.2 s (inner_window hw hs)
  change HasDerivAt _ (deriv u₀ s ((y:Space)+(x:Space))) _
  rw [hv.deriv]
  exact (ContinuousMap.evalCLM ℝ (M := ℂ) ((y:Space)+(x:Space))).hasFDerivAt.comp_hasDerivAt s hv

lemma equation (hs : s ∈ Ioo (-a.T) (a.p+1)) (X : Space) (x : ℝ) :
    let f := lift X u₀ s
    (eps η:ℂ)*lift X (deriv u₀) s x =
      (s-Complex.I)*f x + eps η*(a.R-Complex.I*a.D)*iteratedDeriv 2 f x -
      beta χ*(‖f x‖^2:ℝ)*f x + (η:ℂ)^2*forcing a (X+(x:Space)) := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective X
  obtain ⟨_,v,hv,he⟩ := p.physical.2.2 s hs
  dsimp only
  rw [lift_eq,lift_eq]
  unfold shift
  rw [hv.deriv,iteratedDeriv_comp_const_add (𝕜 := ℝ) 2 (fun z : ℝ => u₀ s z) y,he (y+x)]
  simp only [AddCircle.coe_add]
  ring

end Solution

end LocalPDE
end DelayedHopf
