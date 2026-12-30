module

public import HopfSolutions.Proof.SpinSharp
public import HopfSolutions.Proof.EnergyPoint

/-! The exact scalar evolution of the central coefficient, including the diffusion correction. -/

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

def center (P : Jet) := P .direct 0 0

def scalar (s χ : ℝ) (ξ : ℂ) :=
  ((s:ℂ)-Complex.I-beta χ*(‖ξ‖:ℂ)^2) * ξ

def heatCenter (a : Data) (η : ℝ) (P : Jet) :=
  (a.D*a.Λ)*(eps η:ℂ)*(2*P .direct 0 2)

def rest (a : Data) (η χ : ℝ) (X : Space) (P : Jet) :=
  heatCenter a η P - beta χ*(cubic P .direct 0 0 - center P*center P*P .reflected 0 0) +
    (η:ℂ)^2 * sourceTaylor a X 0

lemma central_conj (hh : rev P = P) : P .reflected 0 0 = conj (center P) := by
  simpa [rev,Channel.other,center] using
    (congrArg (fun Q : Jet => Q .reflected 0 0) hh).symm

lemma central_rhs (hh : rev P = P) (a η χ X s) :
    fastRhs a η χ X (s:ℝ) P .direct 0 0 =
      scalar s χ (center P) + rest a η χ X P := by
  have hs : center P*center P*P .reflected 0 0 = center P*(‖center P‖:ℂ)^2 := by
    rw [central_conj hh,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  rw [rest,hs]
  simp [fastRhs,Channel.coeff,scalar,heatCenter,center]
  ring

lemma center_deriv (g₀ : Run a b η χ X S m P T U) (hs : 0 ∈ S) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => center (U s))
      (scalar (fromVertex a b η χ X t) χ (center (U t)) + rest a η χ X (U t)) t := by
  rw [← central_rhs (g₀.real t)]
  exact g₀.deriv _ ht _ _ hs _ (Nat.zero_le _)

lemma center_le (hr : 0 < r) (hp : Budget m r A P) : ‖center P‖ ≤ A := by
  simpa [center] using hp.point hr .direct 0 0

end Spin
end DelayedHopf
