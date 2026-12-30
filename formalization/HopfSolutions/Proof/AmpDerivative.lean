module

public import HopfSolutions.Proof.AmpResidual

/-! A differential bound for the growing free component relative to the two backgrounds. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Amplify

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}

local notation "F₀" => (actual a b η χ X)
local notation "P₀" => (plateau a η)
local notation "s₁" => (fromVertex a b η χ X)
local notation "z₀" => (Logistic.model a.p P₀ χ ζ)
local notation "U₀" => (fun s => single (z₀ s))
local notation "e₀" => (fun s => Logistic.defect a.p P₀ (s₁ s) (‖z₀ s‖^2))
local notation "G₀" => (fun s => single ((e₀ s:ℂ)*z₀ s))
local notation "Y₀" => (U - V - U₀)
local notation "E₀" => (fun s => total S m r (Y₀ s))
local notation "D₀" => (fun s => cubic (U s) - cubic (V s) - cubic (U₀ s))

def errorRate (p c M B A w E ε H : ℝ) :=
  (p+2*c)*E + (M*(2*(3*(A+(B+w))^2*(E+ε) + (3*B^2*w+3*w^2*B))) + 2*(H*w))

lemma gain (ha : a.Valid) (he : 0 < η) (g₀ : Run a b η χ X S m P T U)
    (h : Conditions F₀ m r T₁ K c M D) (hg : (F₀).Solves m T₁ P V)
    (hk : K*c ≤ 1) (ht : t ∈ Icc 0 T) (hi : T ≤ T₁)
    (hv : Budget m r B (V t)) (hy : Budget m r (E₀ t + ε) (Y₀ t))
    (hw : ‖z₀ t‖ ≤ w) (hj : |e₀ t| ≤ H) :
    Support E₀ (Icc 0 T) t (errorRate a.p c M B (E₀ t+ε) w (E₀ t) ε H) := by
  have hr := h.radius
  have hg₁ := residual (ζ := ζ) ha he g₀ hg ht hi
  have hs := driven h ht ⟨ht.1,ht.2.trans hi⟩ hg₁ hy.cut
    (fun i n _ => forward_heat h.heat ha.p_pos.le h.drift hk i n)
  have hz := (single_budget m r _).le hw
  have hc := two_backgrounds hr hv hz (P := U t) hy
  have hd := (react h (D₀ t) S).trans (mul_le_mul_of_nonneg_left (total_bound hc S) h.cubic)
  have hf : total S m r (G₀ t) ≤ 2*(H*w) := by
    apply total_bound
    apply ((single_budget m r _).le _).bound
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hj hw (norm_nonneg _) ((abs_nonneg _).trans hj)
  exact hs.le (add_le_add le_rfl ((total_add hr.le S m _ _).trans (add_le_add hd hf)))

lemma budget_full (hr : 0 ≤ r) (hg : Budget m r B (V t))
    (hy : Budget m r A (Y₀ t)) (hw : ‖z₀ t‖ ≤ w) :
    Budget m r (A+(B+w)) (U t) := by
  have hh := hy.add hr (hg.add hr ((single_budget m r _).le hw))
  simpa only [Pi.sub_apply,sub_sub,sub_add_cancel] using hh

end Amplify
end DelayedHopf
