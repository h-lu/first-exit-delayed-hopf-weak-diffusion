module

public import HopfSolutions.Proof.PatchCubic

/-! Residual of the unprojected jet equation at a fixed physical displacement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Patch

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

open Rebuild
variable {Z R₀ ξ₀ h h₀ g₀ C C₀ C₁ B₁ K₁ : ℝ} {N₀ : ℤ}
variable {F₁ F₂ : ℕ → ℤ → ℂ} {p₁ p₂ : ℤ → ℂ}

def charge (a : Data) (χ₀ A : ℝ) := 4*(1+χ₀)*A^3 + a.μ * Initial.mass a.σ

lemma residual (ha : a.Valid) (he : η ∈ Ioc 0 1) (hc : |χ| ≤ χ₀)
    (hu : Budget m r A P) (hm : moments 2 (line P .direct)) (hrv : rev P = P)
    (hr : 0 < r) (hz : |Z| ≤ r/2) (hZ : |Z| ≤ a.σ/4) (s : ℝ) (X : Space) :
    let V := value m (N a η) X Z
    let U := V (line P .direct)
    ‖V (physical a η χ X s P (0:Jet)) - (
      (s-Complex.I)*U +
      eps η*(a.R-Complex.I*a.D)*V (spaceD (N a η) (spaceD (N a η) (line P .direct))) -
      beta χ*(‖U‖^2:ℝ)*U + (η:ℂ)^2*DelayedHopf.forcing a (X+(Z:Space)))‖ ≤
      charge a χ₀ A*(1/2)^m := by
  have hl := hu.lines hr
  have hx (n d) : P .reflected n d = conj (P .direct (-n) d) :=
    congrArg (fun Q : Jet => Q .reflected n d) hrv.symm
  let V := value m (N a η) X Z
  let U := V (line P .direct)
  let err := V (line (cubic P) .direct) - (‖U‖^2:ℝ)*U
  let tail := eval m Z (sourceTaylor a X) - DelayedHopf.forcing a (X+(Z:Space))
  have hχ := (abs_nonneg χ).trans hc
  have h₁ : ‖(-beta χ)*err‖ ≤ 2*(1+χ₀)*(2*A^3*(1/2)^m) := by
    rw [norm_mul]
    exact mul_le_mul (Iteration.beta_range hc) (value_cube hl hu hr hx hz _ _) (norm_nonneg _)
      (by positivity)
  have h₂ : ‖(η:ℂ)^2*tail‖ ≤ a.μ * Initial.mass a.σ * (1/2)^m := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ he.1.le he.2)).trans
      (force_tail ha hZ X m)
  have hv : Lines (0:Jet) := (budget_zero m r).lines hr
  have h₃ : V (line (0:Jet) .direct) = 0 := by simp [V,value,eval,Rebuild.synth,line]
  dsimp only
  rw [split_balance hl hm hv]
  apply le_trans (b := ‖(-beta χ)*err + (η:ℂ)^2*tail‖)
  · apply le_of_eq
    congr 1
    dsimp only [V] at h₃
    rw [h₃]
    dsimp only [err,U,tail,V]
    ring
  exact (norm_add_le ..).trans (add_le_add h₁ h₂)
    |>.trans_eq (by unfold charge; ring)

end Patch
end DelayedHopf
