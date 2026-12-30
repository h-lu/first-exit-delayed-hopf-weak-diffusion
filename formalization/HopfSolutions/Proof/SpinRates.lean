module

public import HopfSolutions.Proof.SpinRecovery

/-! Simultaneous differential bounds for the distance and the nonzero frequencies. -/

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

local notation "F₀" => (actual a b η χ X)
local notation "P₀" => (plateau a η)
local notation "s₁" => (fromVertex a b η χ X)
local notation "Z₀" => (Logistic.model a.p P₀ χ ζ)
local notation "q₀" => (Logistic.turn a.p P₀ χ ζ)
local notation "E₀" => (fun s => U s - single (Z₀ s))
local notation "w₀" => (fun s => ‖Z₀ s‖^2)
local notation "e₀" => (fun s => Logistic.defect a.p P₀ (s₁ s) (w₀ s))
local notation "G₀" => (fun s => single ((e₀ s:ℂ)*Z₀ s))
local notation "J₀" => (fun s => Fast.System.react F₀ (excess (U s) (single (Z₀ s)) (single (Z₀ s))) + Fast.System.feed F₀ + G₀ s)
local notation "Y₀" => (state a η χ ζ U)
local notation "D₁" => (fun s => total S m r (Y₀ s))
local notation "H₁" => (fun s => high S m r (Y₀ s))

def factor (a : Data) (M : ℝ) := 48*M*(2+cond a)*(cond a)^2
def rate (a : Data) (M w c R : ℝ) := rise a w c + factor a M * R

lemma factor_nn (ha : a.Valid) (hm : 0 ≤ M) : 0 ≤ factor a M := by
  have := cond_pos ha
  unfold factor
  positivity

lemma distance_arith (ha : a.Valid) (hm : 0 ≤ M) (hw : 0 ≤ x) (hd : x ≤ R)
    (hz : y ≤ 2) (hg : z ≤ M*(2*(6*(2+cond a)*(cond a*x)^2)) + 2*D + 2*(|e| * y)) :
    rise a w c*x + 4*z ≤ rate a M w c R*x + (8*D+16*|e|) := by
  have hf := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hw) (factor_nn ha hm)
  unfold rate factor at *
  linarith only [hg,hf,mul_le_mul_of_nonneg_left hz (abs_nonneg e)]

lemma oscillation_arith (ha : a.Valid) (hm : 0 ≤ M) (hw : 0 ≤ x) (hd : x ≤ R)
    (hy : 0 ≤ y) (hz : y ≤ cond a*H)
    (hg : z ≤ M*(2*(6*(2+cond a)*(cond a*x)*y))) :
    (-3*a.p/2 + rise a w c)*H + 4*z ≤ (-3*a.p/2 + rate a M w c R)*H := by
  have hp := cond_pos ha
  have hf := mul_le_mul_of_nonneg_left (mul_le_mul hd hz hy (hw.trans hd))
    (show 0 ≤ 48*M*(2+cond a)*cond a by positivity)
  unfold rate factor
  linarith only [hg,hf]

lemma distance (ha : a.Valid) (he : 0 < η) (hc : |χ| ≤ 1)
    (h : Conditions F₀ m r T₁ K c M D) (g₀ : Run a b η χ X S m P T U)
    (hm : Margin a η χ c) (hs : 0 ∈ S)
    (hi : I ⊆ Icc 0 T) (ht : t ∈ I) (ht' : t ∈ Icc 0 T₁)
    (hz : ‖Z₀ t‖ ≤ 2) (hd : D₁ t ≤ R) (hu : R ≤ 1) :
    Support D₁ I t (rate a M (w₀ t) c R*D₁ t + (8*D+16*|e₀ t|)) := by
  have hr := h.radius.le
  have hb := size (η := η) (ζ := ζ) ha hc hr hs (g₀.kept t) hz (hd.trans hu)
  have hq := hz.trans (le_add_of_nonneg_right (cond_pos ha).le)
  have hd₁ : Budget m r (cond a * D₁ t) (E₀ t) := recover ha hc hr hs (g₀.kept t)
  have hg := source_total (a := a) (b := b) (η := η) (χ := χ) (X := X) (ζ := ζ) (U := U) (t := t)
    (A := 2+cond a) (H := cond a * D₁ t) h hb hq hd₁ S
  apply (support (ζ := ζ) ha he hc h g₀ hi ht ht' (Finset.Subset.refl S)
    (fun n _ => damping_all ha hm h.drift (w₀ t) n)).le
  exact distance_arith (x := D₁ t) (e := e₀ t) (z := total S m r (J₀ t)) (y := ‖Z₀ t‖) ha h.cubic (total_nn hr ..) hd hz hg

lemma oscillation (ha : a.Valid) (he : 0 < η) (hc : |χ| ≤ 1)
    (h : Conditions F₀ m r T₁ K c M D) (g₀ : Run a b η χ X S m P T U)
    (hm : Margin a η χ c) (hs : 0 ∈ S)
    (hi : I ⊆ Icc 0 T) (ht : t ∈ I) (ht' : t ∈ Icc 0 T₁)
    (hz : ‖Z₀ t‖ ≤ 2) (hd : D₁ t ≤ R) (hu : R ≤ 1) :
    Support H₁ I t ((-3*a.p/2 + rate a M (w₀ t) c R)*H₁ t) := by
  have hr := h.radius.le
  have hb := size (η := η) (ζ := ζ) ha hc hr hs (g₀.kept t) hz (hd.trans hu)
  have hq := hz.trans (le_add_of_nonneg_right (cond_pos ha).le)
  have hd₁ : Budget m r (cond a * D₁ t) (E₀ t) := recover ha hc hr hs (g₀.kept t)
  have hg := source_high (a := a) (b := b) (η := η) (χ := χ) (X := X) (ζ := ζ) (U := U) (t := t)
    (A := 2+cond a) (H := cond a * D₁ t) h (g₀.kept t) hb hq hd₁
  have hv := support (ζ := ζ) ha he hc h g₀ hi ht ht' (Finset.erase_subset 0 S)
    (fun n hn => damping ha hm h.drift (w₀ t) (Finset.mem_erase.mp hn).1)
  apply hv.le
  exact oscillation_arith (x := D₁ t) (y := high S m r (U t)) (H := H₁ t) (z := high S m r (J₀ t)) ha h.cubic (total_nn hr ..) hd (total_nn hr ..)
    (high_lower ha hc hr) hg

end Spin
end DelayedHopf
