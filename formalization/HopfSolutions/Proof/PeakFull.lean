module

public import HopfSolutions.Proof.PeakPrior

/-! Uniform approximation throughout the history ending at the last peak time. -/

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


def Full (a : Data) (b : Setup) (χ₀ : ℝ) :=
  ∀ C δ : ℝ, 0 < δ → Uniform a χ₀ fun η χ u =>
    0 < last a b η χ u C ∧ last a b η χ u C ∈ a.window ∧
    ∀ h : ℝ, stamp a η χ h ∈ Icc (-a.T) (last a b η χ u C) →
      ∀ X, Controlled a η δ (profile a b η χ u .mixed h X) (u (stamp a η χ h) X)

theorem full (ha : a.Valid) (hb : b.Valid a h₁) (hl : ClockExists a)
    (hs : SignalBounds a b χ₀ d) (hh : History a b χ₀) (hp : Post a b χ₀) :
    Full a b χ₀ := by
  intro C δ hd
  filter_upwards [eta_small,last_range ha hb hl hs C,prior ha hh hs hd,hp C δ hd]
    with η he h₀ h₂ h₃ χ hc u hu
  obtain ⟨hi,hw,hf⟩ := h₀ _ hc _ hu
  refine ⟨hi,hw,fun h ht X => ?_⟩
  by_cases hx : Past a b η χ X (stamp a η χ h)
  · exact h₂ _ hc _ hu h ⟨ht.1,ht.2.trans hf⟩ X hx
  unfold Past at hx
  push Not at hx
  have ht' := ht.2
  rw [edge_eq] at ht'
  exact h₃ _ hc _ hu X hx.1 h ((stamp_order he.1 a χ).le_iff_le.mp ht') hx.2.le

lemma stamp_surj (he : 0 < η) (a χ s) : ∃ h, stamp a η χ h = s :=
  ⟨(s-sc a η χ)/η^3,by rw [stamp,mul_div_cancel₀ _ (pow_pos he 3).ne',add_sub_cancel]⟩

lemma margin (ha : a.Valid) (hd : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), plateau a η + δ^2/2 ≤ (√a.p+δ)^2 := by
  have ht := (Logistic.plateau_tendsto a).eventually_le_const
    (show a.p < a.p+δ^2/2 by nlinarith)
  filter_upwards [ht] with η hh
  nlinarith only [hh,Real.sq_sqrt ha.p_pos.le,mul_nonneg (Real.sqrt_nonneg a.p) hd.le]

theorem Full.window (hf : Full a b χ₀) (ha : a.Valid) (hs : SignalBounds a b χ₀ d) :
    PeakWindow a b χ₀ := by
  refine ⟨Logistic.prior ha hs,?_⟩
  intro C δ hd
  filter_upwards [hf C (δ^2/2) (by positivity),margin ha hd,eta_small]
    with η hh h₀ he χ hc u hu
  obtain ⟨_,hw,h₁⟩ := hh _ hc _ hu
  refine ⟨hw,fun s ht => ?_⟩
  obtain ⟨l,rfl⟩ := stamp_surj he.1 a χ s
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ √a.p+δ)).mpr
  intro X
  have h₂ := (h₁ l ⟨(neg_nonpos.mpr ha.T_pos.le).trans ht.1,ht.2⟩ X).1
  have h₃ := (Logistic.mem (ha.plateau_pos he.1) b χ u .mixed l X).2
  exact le_of_sq_le_sq (by linarith only [h₀,(abs_le.mp h₂).2,h₃]) (by positivity)

end Peak
end DelayedHopf
