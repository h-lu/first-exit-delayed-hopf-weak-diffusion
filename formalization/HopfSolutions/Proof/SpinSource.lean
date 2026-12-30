module

public import HopfSolutions.Proof.SpinSupport
public import HopfSolutions.Proof.BandCross

/-! Source bounds and the exact cancellation of all spatially constant terms off the mean. -/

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

lemma feed_off (a b η χ X i) (hn : n ≠ 0) : (actual a b η χ X).feed i n = 0 := by
  funext d
  simp [actual,coefficients,hn]

lemma feed_weight (h : Conditions F₀ m r T K c M D) :
    Control m r freq (F₀).feed D := by
  intro i S
  apply le_of_eq_of_le _ (h.source i S)
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n = 0
  · simp [hn,freq]
  simp [line,feed_off _ _ _ _ _ _ hn,pnorm]

lemma excess_high (P i) (hn : n ≠ 0) (d) (z₀ : ℂ) :
    excess P (single z₀) (single z₀) i n d =
    excess P (low P) (single z₀) i n d := by
  have hh := low_cubic (single z₀) i hn
  rw [low_single] at hh
  simp only [excess,Pi.sub_apply,hh,low_cubic _ _ hn,tangent_single,
    single_vanish _ _ hn,low,ite_eq_right hn,Pi.zero_apply]

lemma source_off (hn : n ≠ 0) (i d) :
    J₀ t i n d =
      (F₀).react (excess (U t) (low (U t)) (single (Z₀ t))) i n d := by
  simp only [Pi.add_apply,feed_off _ _ _ _ _ _ hn,Pi.zero_apply,single_vanish _ _ hn,add_zero,
    Fast.System.react,Pi.smul_apply,smul_eq_mul,excess_high _ _ hn]


lemma source_total (h : Conditions F₀ m r T K c M D)
    (hp : Budget m r A (U t)) (hq : ‖Z₀ t‖ ≤ A)
    (hd : Budget m r H (E₀ t)) (S) :
    total S m r (J₀ t) ≤ M*(2*(6*A*H^2)) + 2*D + 2*(|e₀ t| * ‖Z₀ t‖) := by
  have hr := h.radius.le
  apply (total_add hr ..).trans
  apply add_le_add
  · apply (total_add hr ..).trans
    exact add_le_add ((Band.react h _ _).trans (mul_le_mul_of_nonneg_left
      (total_bound (quadratic h.radius hp ((single_budget ..).le hq) hd) _) h.cubic))
        (total_bound (feed_weight h) _)
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul]
  exact total_bound (single_budget ..).bound S

lemma source_high (h : Conditions F₀ m r T K c M D) (hh : Kept S m (U t))
    (hp : Budget m r A (U t)) (hq : ‖Z₀ t‖ ≤ A)
    (hd : Budget m r H (E₀ t)) :
    high S m r (J₀ t) ≤ M*(2*(6*A*H*high S m r (U t))) := by
  have hb := excess_off h.radius hh hp ((single_budget ..).le hq) (low_single _) hd
  refine Eq.trans_le (total_congr (fun i n hn d _ => source_off
    (Finset.mem_erase.mp hn).1 i d) r) ?_
  exact (Band.react h _ _).trans (mul_le_mul_of_nonneg_left (total_bound hb _) h.cubic)

end Spin
end DelayedHopf
