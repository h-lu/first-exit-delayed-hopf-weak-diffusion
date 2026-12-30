module

public import HopfSolutions.Proof.ShiftEquation

/-! Comparison in both time directions for the linearized mixed problem. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Shift

open Tracks Spectral Passage Growth Dependence Recenter
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

variable {Y Z : ℝ → Jet} {T : ℝ} {π₀ : Channel → ℤ → ℂ}

open Fast
variable {G₁ : Fast.System} {k₁ : ℕ}
variable {ρ ν σ : ℝ} {E : ℝ → Jet} {u : ℝ → ℝ} {J₀ : Finset ℤ}

def weight (ρ t : ℝ) := Real.exp (2*ρ*t)
lemma weight_one (hp : 0 < ρ) (ht : 0 ≤ t) : 1 ≤ weight ρ t :=
  Real.one_le_exp_iff.mpr (by positivity)
lemma weight_pos (ρ t : ℝ) : 0 < weight ρ t := Real.exp_pos _

structure Coupled (G₁ : Fast.System) (m : ℕ) (r T C M A ρ B : ℝ)
    (Y Z E : ℝ → Jet) : Prop where
  hp : 0 < ρ
  hr : 0 < r
  hb : 0 ≤ B
  hm : 0 ≤ M
  factor : ∀ i, ‖G₁.factor i‖ ≤ M
  tiny : M*(3*A^2) ≤ ρ/8
  cost : ∀ t ∈ Icc 0 T, ∀ i n,
    ‖G₁.shift t i n‖ + loss m r (G₁.first i n) (G₁.second i n)/r*m ≤ C*freq n
  forward : ∀ i n, n ≠ 0 → -(G₁.heat i n).re + C*freq n ≤ ρ
  backward : ∀ i, (G₁.heat i 0).re + C*freq 0 ≤ -3*ρ
  state : ∀ t ∈ Icc 0 T, Fast.Budget m r A (Y t)
  cont : ∀ i n d, ContinuousOn (fun t => Z t i n d) (Icc 0 T)
  size : ∃ L ≥ (0:ℝ), ∀ t ∈ Icc 0 T, Mass m r L (Z t)
  error : ∀ t ∈ Icc 0 T, Control m r (fun _ => 1) (E t) (ρ*B)
  equation : ∀ t ∈ Icc 0 T, ∀ i n d, d ≤ m → HasDerivWithinAt (fun s => Z s i n d)
    (variation G₁ t (Y t) (Z t) i n d + E t i n d) (Icc 0 T) t
  left : ∀ i (S : Finset ℤ), 0 ∉ S → ∑ n ∈ S, pnorm m r (Z 0 i n) ≤ B
  right : ∀ i, pnorm m r (Z T i 0) ≤ B*weight ρ T

def drive (G₁ : Fast.System) (t : ℝ) (P Q J : Jet) := G₁.react (tangent P Q) + J

def Envelope (m : ℕ) (r T ρ L : ℝ) (Z : ℝ → Jet) :=
  ∀ t ∈ Icc 0 T, Mass m r (L*weight ρ t) (Z t)


namespace Coupled
variable (h : Coupled G₁ m r T C M A ρ B Y Z E)
include h

lemma drive_sum (hL : 0 ≤ L) (hz : Envelope m r T ρ L Z) (ht : t ∈ Icc 0 T)
    (i) (S : Finset ℤ) :
    ∑ n ∈ S, pnorm m r (drive G₁ t (Y t) (Z t) (E t) i n) ≤
      ρ*((B+L/8)*weight ρ t) := by
  have hh := (hz t ht).tangent h.hr (h.state t ht)
  have he : Control m r (fun _ => 1) (G₁.react (tangent (Y t) (Z t)))
      (M*(3*A^2*(L*weight ρ t))) := by
    apply Fast.scale_control hh h.hm
    intro i n
    rw [Fast.System.react,pnorm_scale,one_mul,one_mul]
    exact mul_le_mul_of_nonneg_right (h.factor i) (pnorm_nn h.hr.le _ _)
  have hv := Fast.add_control h.hr.le (fun _ => le_rfl) he (h.error t ht) i S
  simp only [one_mul,line] at hv
  apply hv.trans
  have hh' := mul_le_mul_of_nonneg_right h.tiny (mul_nonneg hL (weight_pos ρ t).le)
  have hj := le_mul_of_one_le_right (mul_nonneg h.hp.le h.hb) (weight_one h.hp ht.1)
  linarith only [hh',hj]

lemma short (ht : t ∈ Icc 0 T) : Short m (Z t) := by
  obtain ⟨_,_,hl⟩ := h.size
  exact (hl _ ht).cut

lemma mode_cost (ht : t ∈ Icc 0 T) (i n) :
    pnorm m r (G₁.lin t (Z t) i n + drive G₁ t (Y t) (Z t) (E t) i n) ≤
      C*freq n*pnorm m r (Z t i n) + pnorm m r (drive G₁ t (Y t) (Z t) (E t) i n) :=
  (pnorm_add h.hr.le ..).trans (add_le_add (lin_mode h.hr (h.short ht) (h.cost t ht i n)) le_rfl)

end Coupled

end Shift
end DelayedHopf
