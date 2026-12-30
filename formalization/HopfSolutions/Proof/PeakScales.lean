module

public import HopfSolutions.Proof.PeakEnd

/-! Converting the near-minimum estimate to the growth criterion even at cancellations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Peak

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

open Amplify
variable {Z h h₀ g₀ C C₀ C₁ C₅ B₁ K₁ M₁ D₀ ρ₀ ι : ℝ}
variable {C₆ : Covers}

open Saturate
variable {H₀ L₁ Δ t₀ h₁ κ : ℝ}
variable {A₀' : Waves} {j₁ j₂ : ℕ}
local notation "m₁" => (smallDegree η)
local notation "r₁" => (Fast.width η)
local notation "T₀" => (Fast.terminal η)
local notation "F₀" => (Fast.actual a b η χ X)
local notation "s₁" => (fromVertex a b η χ X)
local notation "P₀" => (plateau a η)
local notation "A₁" => (K*Real.sqrt η)
local notation "Z₁" => (Amplify.origin a b η χ u X)
local notation "Z₂" => (Logistic.model a.p P₀ χ Z₁)
local notation "V₃" => (fun t => single (Z₂ t))
local notation "C₁'" => (Amplify.price₀ a K M)
local notation "C₂" => (Spin.cond a*Spin.boundCost a K M v)
local notation "C₃" => (Spin.powerPrice a K M v)
local notation "a₁" => (η^(8/3:ℝ))
local notation "A₂" => (‖Prod.fst (signal a b η χ u X)‖)
local notation "w₁" => (Logistic.ray a.p (a₁*A))
local notation "q₁" => (Logistic.seed a b η χ u X)
local notation "w₂" => (Logistic.ray a.p q₁)
local notation "t₁" => (thresholdTime a b η χ u X v)
local notation "D₁" => (fun s => Logistic.weight P₀ (‖Z₂ s‖^2))
local notation "J₁" => (Start a b η χ X S m₁ r₁ K A₁ K (η^2*K) A₁ x P V Z₁ (a₁*A) (Amplify.fee a M*η^α))
local notation "g₁'" => (Spin.Stage a b η χ u X V₀ K M v α x T P V S U)
local notation "V₁" => (fun t => Patch.draw m₁ (N a η) X (U t))
local notation "P₁" => (Fast.selected a b η χ u X)
local notation "S₁" => (Fast.solution a b η χ u X)
local notation "X₀" => (X ∈ sublevel a η b.g₀)
local notation "I₀'" => (Input a b η χ u X V₀ K P₁ S₁)
local notation "J₂" => (Patch.Ready a b K (Saturate.bound a K) D H C η d)
local notation "T₂" => (Traced a b η χ u X U T (η^d))
local notation "ε₁" => (η^α)
local notation "hD" => (V₀ η χ u X ≤ M*ε₁*A₂)
local notation "pT" => (Logistic.Timing a.p η q₁ v t₁ C₀)
local notation "U₀" => (Supply a b χ₀ V₀ K D H)
local notation "A₃" => (2+Spin.cond a)
local notation "C₄" => (latePrice A₃ C₂ C₃ a.p v)
local notation "W₀" => (profile a b η χ u Extraction.mixed)
local notation "D₂" => (sensitivity a b η χ u)
local notation "y₁" => (fun h => sc a η χ + η^3*h)
local notation "height₁" => (Logistic.height a b η χ X)
local notation "a₀" => (localUpper a b η χ u X)
local notation "m₀" => (mEta a b η χ u Extraction.mixed)
local notation "q₀" => (qStar a b η χ u Extraction.mixed)
local notation "G₁" => (gap a η X)
local notation "β₁" => (1/10:ℝ)
local notation "Q₁" => (Controlled a η δ (W₀ (height₁ T) X) (u (s₁ T) X))


lemma tiny_scale :
    ∀ᶠ η in 𝓝[>] (0:ℝ), η^(3/4:ℝ)*L η ≤ η^β₁*η^(5/8:ℝ) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1/40)).neg
  rw [neg_zero] at h
  filter_upwards [eta_small,h.eventually_le_const zero_lt_one] with η he hh
  rw [← Real.rpow_add he.1,show (3/4:ℝ) = 1/40+(1/10+5/8) by norm_num,
    Real.rpow_add he.1,mul_right_comm,L_eq,mul_neg,mul_comm (η^(1/40:ℝ))]
  exact mul_le_of_le_one_left (Real.rpow_nonneg he.1.le _) hh

lemma ray_small (K : ℝ) (hv : 0 < v) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), K*η^(1/8:ℝ) ≤ v ∧ K*η^(1/8:ℝ) ≤ η^β₁ := by
  filter_upwards [eta_small,(Logistic.scale_mul (by norm_num : (0:ℝ) < 1/8) K).eventually_le_const hv,
    (Logistic.scale_mul (by norm_num : (0:ℝ) < 1/40) K).eventually_le_const zero_lt_one]
    with η he h₁ h₂
  refine ⟨h₁,?_⟩
  rw [show (1/8:ℝ) = 1/40+β₁ by norm_num,Real.rpow_add he.1,← mul_assoc]
  exact mul_le_of_le_one_left (Real.rpow_nonneg he.1.le _) h₂

lemma suitable (ha : a.Valid) (he : η ∈ Ioc 0 1) (hq : 0 < q₀)
    (hm : 0 ≤ M) (ht : 0 ≤ T) (hy : height₁ T ≤ edge a η m₀ C)
    (hh : V₀ η χ u X ≤ M * η^(3/4:ℝ)*L η*a₀)
    (hs : η^(3/4:ℝ)*L η ≤ η^β₁*η^(5/8:ℝ))
    (hr : Real.exp (a.p*C)*η^(1/8:ℝ) ≤ v ∧ Real.exp (a.p*C)*η^(1/8:ℝ) ≤ η^β₁) :
    Suitable a b η χ u X V₀ M v β₁ T := by
  have hη := he.1
  have hp : 0 < a₀ := mul_pos (Real.exp_pos _) hq
  let J := η^(5/8:ℝ)*a₀
  have hj : 0 < J := by unfold J; positivity
  have h₁ : V₀ η χ u X ≤ M*η^β₁*J := by
    rw [mul_assoc M] at hh
    apply hh.trans
    unfold J
    rw [← mul_assoc (M*_),mul_assoc M (η^β₁)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hm) hp.le
  rcases le_total A₂ J with h|h
  · right
    have h₂ := little_ray ha hη hq hy
    refine ⟨J,hj,h,h₁,?_,h₂.trans hr.1⟩
    have h₃ : a₁*J ≤ η^β₁ := (le_mul_of_one_le_right
      (by positivity : 0 ≤ a₁*J) (Real.one_le_exp (mul_nonneg ha.p_pos.le ht))).trans
        (h₂.trans hr.2)
    apply (pow_le_pow_left₀ (by positivity) h₃ 2).trans
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hη.le he.2 (by norm_num))
  exact Or.inl ⟨h₁.trans (mul_le_mul_of_nonneg_left h (by positivity)),hj.trans_le h⟩

end Peak
end DelayedHopf
