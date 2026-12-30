module

public import HopfSolutions.Proof.SpinDamping
public import HopfSolutions.Proof.AmpDrift

/-! Differentiating the phase and converting the off-diagonal term. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spin

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

def shiftPhase (χ w : ℝ) (i : Channel) :=
  i.coeff (Complex.I * (1 + (χ:ℂ)*w))

lemma phase_deriv (hp : 0 < p) (hP : 0 < B) (χ ζ t i) :
    HasDerivAt (fun s => i.coeff (conj (Logistic.turn p B χ ζ s)))
      (shiftPhase χ (‖Logistic.model p B χ ζ t‖^2) i *
        i.coeff (conj (Logistic.turn p B χ ζ t))) t := by
  rw [Logistic.model_sq hP]
  have h := Logistic.axis_deriv hp hP χ ‖ζ‖ (Logistic.direction ζ) t
  cases i
  · convert h.star using 1
    <;> simp [shiftPhase,Channel.coeff,Logistic.turn,← starRingEnd_apply]
    ring
  · simp [shiftPhase,Channel.coeff,Logistic.turn]
    convert h using 1
    push_cast
    ring

lemma reflected (hξ : ‖ξ‖ = 1) (hζ : ζ = ξ*(y:ℂ)) (i : Channel) :
    i.coeff (conj ξ) * (i.coeff ζ)^2 = (‖ζ‖:ℂ)^2 * i.other.coeff (conj ξ) := by
  have he : ξ * conj ξ = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hξ]; simp
  subst ζ
  rw [norm_mul,hξ,one_mul,Complex.norm_real,Real.norm_eq_abs,← Complex.ofReal_pow,sq_abs]
  cases i <;> simp only [Channel.coeff,id_eq,Channel.other,map_mul,Complex.conj_ofReal,
    starRingEnd_self_apply,Complex.ofReal_pow]
  · linear_combination ξ*y^2*he
  · linear_combination (conj ξ)*y^2*he

lemma model_reflected (p B χ ζ t) (i : Channel) :
    i.coeff (conj (Logistic.turn p B χ ζ t)) * (i.coeff (Logistic.model p B χ ζ t))^2 =
    (‖Logistic.model p B χ ζ t‖:ℂ)^2 * i.other.coeff (conj (Logistic.turn p B χ ζ t)) :=
  reflected (Logistic.turn_norm ..) (y := Logistic.radius B (Logistic.ray p ‖ζ‖ t)) rfl i

end Spin
end DelayedHopf
