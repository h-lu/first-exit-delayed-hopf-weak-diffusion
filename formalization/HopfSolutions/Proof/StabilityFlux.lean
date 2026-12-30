module

public import HopfSolutions.Proof.StabilityCurrent

/-! Integration by parts with a compact cutoff and a moving cone weight. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Stability

open DampingEnergy LocalPDE Persist Picard
variable {a : Data} {η χ s t r R x y z v δ ε A B C D H K M P c q b m j T : ℝ}
variable {u : Trajectory} {X : Space}
variable {w w' V V' g h e k Z W ξ ζ ω β : ℂ}
variable {U U' Y Y' F F' G G' : ℝ → ℝ → ℂ} {f g₀ h₀ : ℝ → ℂ}

def flux (a : Data) (η χ c T t : ℝ) (f g₀ : ℝ → ℂ) (z : ℝ) :=
  (η^2) * ((weight η c T t z)^2*transport a χ (η^2) f g₀ z)

def divergence (a : Data) (η χ c T t : ℝ) (f g₀ : ℝ → ℂ) (z : ℝ) :=
  2*(weight η c T t z)*(weightD η c T t z)*transport a χ (η^2) f g₀ z+(weight η c T t z)^2*changeRate a χ (η^2) f g₀ z

lemma derivative (he : 0 < η) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g₀)
    (a χ c T t z) :
    HasDerivAt (flux a η χ c T t f g₀) (divergence a η χ c T t f g₀ z) z := by
  have h := ((weight_deriv he c T t z).pow 2).mul (transport_deriv a χ (sq_pos_of_pos he) hf hg z)
  convert h.const_mul (η^2) using 1
  · rfl
  simp only [divergence,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp

lemma divergence_cont (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g₀) (a η χ c T t) :
    Continuous (divergence a η χ c T t f g₀) := by
  have hw := weight_cont η c T t
  exact (((continuous_const.mul hw).mul (weightD_cont ..)).mul (transport_cont a χ _ hf hg)).add
    ((hw.pow 2).mul (changeRate_cont a χ _ hf hg))

lemma flux_integral (he : 0 < η) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g₀)
    (a χ c T t) :
    (∫ z in -(Picard.reach η)..(Picard.reach η), divergence a η χ c T t f g₀ z) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => derivative he hf hg a χ c T t z)
    ((divergence_cont hf hg a η χ c T t).intervalIntegrable _ _)]
  simp [flux,weight,ψ,(vanish (span η) (Picard.reach η)).1,(vanish (span η) (Picard.reach η)).2]

end Stability
end DelayedHopf
