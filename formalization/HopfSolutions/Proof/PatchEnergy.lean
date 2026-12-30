module

public import HopfSolutions.Proof.PatchInitial
public import HopfSolutions.Proof.CompareUniform

/-! Local energy and pointwise control with a variable duration and arbitrary fixed upper bounds. -/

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

open LocalPDE
variable {Φ Ψ : ℝ → ℝ → ℂ} {f₁ f₂ : ℝ → ℂ}

lemma enlarge (q₀ : Solution a η χ K H u) (hk : K ≤ M) : Solution a η χ M H u :=
  ⟨q₀.physical,fun _ hs => (q₀.bounded _ hs).trans hk,q₀.finite,q₀.local_grad⟩

def lossRate (a : Data) (χ₀ K M : ℝ) := loss a (lipCost a χ₀ K) (K+M)

lemma energy (p₀ : Error a (η^2) l h r (K+M) (lipCost a χ₀ K) ε Φ Ψ)
    (hr : 4*r ≤ 1) (ht : t ∈ Icc l h) (he : 0 < η)
    (hd : h-l ≤ eps η * y) :
    LocalPDE.mass (η^2) r (Φ t) ≤ (Real.exp (lossRate a χ₀ K M*y)*ε)^2 := by
  apply (p₀.evolve ht).trans
  rw [mul_pow,sq (Real.exp _),← Real.exp_add]
  apply mul_le_mul _ (mul_le_of_le_one_left (sq_nonneg _) hr)
    (mul_nonneg (mul_nonneg (by norm_num) p₀.width) (sq_nonneg _)) (Real.exp_pos _).le
  rw [Real.exp_le_exp,div_le_iff₀ (by positivity),← pow_mul]
  have hh := (sub_le_sub ht.2 (le_refl l)).trans hd
  have hh' := mul_le_mul_of_nonneg_left hh (loss_pos p₀.valid p₀.cost (K+M)).le
  unfold eps at hh'
  unfold lossRate
  norm_num
  linarith only [hh']

def traceCost (A H D : ℝ) := 4*(2+A^2+(2*H+4*D^2))

lemma point (he : 0 < η) (hr : r ∈ Icc (0:ℝ) 1)
    (hw : LocalPDE.decay (η^2) r ≤ 1/2) (hu : ContDiff ℝ 2 f₁) (hv : ContDiff ℝ 2 f₂)
    (hb : ∀ x ∈ Icc (-r) r, ‖(f₁-f₂) x‖ ≤ A)
    (hq : 0 < ε) (hm : LocalPDE.mass (η^2) r (f₁-f₂) ≤ ε^2)
    (hg : LocalPDE.half (η^2) r (LocalPDE.grad (η^2) f₁) ≤ H)
    (hd : ∀ x ∈ Icc (-r) r, ‖LocalPDE.grad (η^2) f₂ x‖ ≤ D) :
    ‖(f₁-f₂) 0‖^2 ≤ traceCost A H D * ε / η^2 := by
  have hh := (half_sub hr.1 hu hv (η^2)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hg zero_le_two)
      (mul_le_mul_of_nonneg_left (half_bound hr.1 hv hd) zero_le_two))
  have ht := LocalPDE.point (sq_pos_of_pos he) hr.1 hw (hu.sub hv) hb hq hm hh
  rw [le_div_iff₀ (sq_pos_of_pos he),mul_comm]
  apply ht.trans
  unfold traceCost
  rw [mul_right_comm 4 _ ε]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hr.2 (sq_nonneg A),
    mul_le_mul_of_nonneg_right hr.2 (sq_nonneg D)]

end Patch
end DelayedHopf
