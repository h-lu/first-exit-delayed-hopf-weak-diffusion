module

public import HopfSolutions.Proof.OscValue
public import HopfSolutions.Proof.FactorAvoid

/-! Comparison on a disk from the local product over complex zeros. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Oscillation

open Tracks Spectral Passage Growth Dependence Shift
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j l₀ : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

open Metric
variable {ρ ν θ h G₁ τ : ℝ}

variable {f₀ g₀ : ℂ → ℂ} {Δ : ZeroDisk} {Λ : Cover} {u₀ : Trajectory}

def product (Δ : ZeroDisk) (x : ℝ) (ξ : ℂ) := ‖∏ i, ((x:ℂ)+ξ-Δ.Z i)‖

structure ProductOn (f₀ : ℂ → ℂ) (Δ : ZeroDisk) (d : ℕ) (x R K : ℝ) : Prop where
  count : Δ.k ≤ d
  pos : 0 < K
  floor : ∀ ξ, ‖ξ‖ ≤ R → K⁻¹*product Δ x ξ ≤ ‖f₀ ξ‖
  upper : ∀ ξ, ‖ξ‖ ≤ R → ‖f₀ ξ‖ ≤ K*product Δ x ξ

def ratio (d : ℕ) := 1+4*((d:ℝ)+1)
def cost (d : ℕ) (K : ℝ) := K*(ratio d)^d*K
lemma ratio_one (d : ℕ) : 1 ≤ ratio d := by unfold ratio; exact le_add_of_nonneg_right (by positivity)
lemma cost_pos (d : ℕ) (hk : 0 < K) : 0 < cost d K := by
  have := ratio_one d
  unfold cost
  positivity

lemma spread (hz : ‖ξ‖ ≤ R) (hw : ‖w‖ ≤ R)
    (hd : R ≤ 2*((d:ℝ)+1)*‖(x:ℂ)+w-z‖) :
    ‖(x:ℂ)+ξ-z‖ ≤ ratio d*‖(x:ℂ)+w-z‖ := by
  have ht := norm_add_le ((x:ℂ)+w-z) (ξ-w)
  rw [show (x:ℂ)+w-z+(ξ-w) = x+ξ-z by ring] at ht
  unfold ratio
  linarith only [hd,ht,hz,hw,norm_sub_le ξ w]

namespace ProductOn
variable (p₀ : ProductOn f₀ Δ d x R K)
include p₀

lemma compare (hz : ‖ξ‖ ≤ R) (hw : ‖w‖ ≤ R)
    (hd : ∀ i, R ≤ 2*((d:ℝ)+1)*‖(x:ℂ)+w-Δ.Z i‖) :
    ‖f₀ ξ‖ ≤ cost d K * ‖f₀ w‖ := by
  have hk := p₀.pos
  have hp := ratio_one d
  have h₁ : product Δ x ξ ≤ (ratio d)^d*product Δ x w := by
    simp only [product,norm_prod]
    apply (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => spread hz hw (hd i))).trans
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp p₀.count)
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  have h₂ := (inv_mul_le_iff₀ hk).mp (p₀.floor _ hw)
  exact (p₀.upper _ hz).trans ((mul_le_mul_of_nonneg_left (h₁.trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))) hk.le).trans_eq (by unfold cost; ring))

lemma diameter (hr : 0 < R) :
    ∃ y : ℝ, |y| ≤ R ∧ ∀ ξ : ℂ, ‖ξ‖ ≤ R → ‖f₀ ξ‖ ≤ cost d K * ‖f₀ y‖ := by
  have hp : 0 < 2*((d:ℝ)+1) := by positivity
  have hs := div_pos hr hp
  obtain ⟨y,hy,hh⟩ := Factor.spaced x hs Δ.Z p₀.count
  have h₁ : |y-x| ≤ R := by
    apply hy.trans
    apply le_trans (mul_le_mul_of_nonneg_right (show 2*(d:ℝ) ≤ 2*((d:ℝ)+1) by linarith) hs.le)
    exact (mul_div_cancel₀ _ hp.ne').le
  refine ⟨y-x,h₁,fun ξ hz => p₀.compare (w := ((y-x:ℝ):ℂ)) hz (by rw [Complex.norm_real,Real.norm_eq_abs]; exact h₁) ?_⟩
  intro i
  rw [Complex.ofReal_sub,add_sub_cancel]
  exact (div_le_iff₀' hp).mp (hh i)

lemma away (hr : R ∈ Ioc 0 1) (hd : ∀ i, 2*R ≤ |x-(Δ.Z i).re|)
    (hw : ‖w‖ ≤ R) :
    K⁻¹*R^d ≤ ‖f₀ w‖ ∧ ∀ ξ : ℂ, ‖ξ‖ ≤ R → ‖f₀ ξ‖ ≤ cost d K * ‖f₀ w‖ := by
  have hv (i) : R ≤ ‖(x:ℂ)+w-Δ.Z i‖ := by
    have h₁ := Complex.abs_re_le_norm ((x:ℂ)-Δ.Z i)
    rw [Complex.sub_re,Complex.ofReal_re] at h₁
    have h₂ := norm_sub_le ((x:ℂ)+w-Δ.Z i) w
    rw [show (x:ℂ)+w-Δ.Z i-w = x-Δ.Z i by ring] at h₂
    linarith only [hd i,h₁,h₂,hw]
  refine ⟨(mul_le_mul_of_nonneg_left (Factor.product_floor p₀.count hr.1 hr.2 hv)
    (inv_nonneg.mpr p₀.pos.le)).trans (p₀.floor _ hw),fun _ hz => p₀.compare hz hw ?_⟩
  exact fun i => (hv i).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) d]))

end ProductOn

end Oscillation
end DelayedHopf
