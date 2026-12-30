module

public import HopfSolutions.Proof.PeakPast

/-! Uniform smallness before the local vertices, starting from the original initial data. -/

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


lemma wave_size (hp : BoundedPair a η χ) (hA : CarrierPair a η χ A₀') (i t X) :
    ‖A₀' i t X‖ ≤ √a.M :=
  le_of_sq_le_sq ((hp.2 _ hA i t X).trans (Real.sq_sqrt ((sq_nonneg _).trans (hp.2 _ hA i t X))).ge) (Real.sqrt_nonneg _)

lemma sum_size (hp : BoundedPair a η χ) (hA : CarrierPair a η χ A₀') (t X) :
    ‖sum a η A₀' t X‖ ≤ 2*√a.M := by
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,norm_wave,norm_wave,one_mul,one_mul,two_mul]
  exact add_le_add (wave_size hp hA ..) (wave_size hp hA ..)

lemma past_bound (he : η ∈ Ioc 0 1) (hp : BoundedPair a η χ)
    (hk : 0 ≤ K) (hb : Before a b η χ u K)
    (hs : s ∈ Icc (entry a b η) (finish a b η)) (hx : Past a b η χ X s) :
    ‖u s X‖ ≤ (K+2*√a.M)*√η := by
  obtain ⟨A,hA⟩ := hp.1.exists
  have h := hb A hA s hs X hx
  apply (norm_le_norm_sub_add _ _).trans
  rw [add_mul,mul_comm (2*√a.M)]
  apply add_le_add (h.trans (mul_le_mul_of_nonneg_left _ hk))
  · rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (sum_size hp hA ..) (Real.sqrt_nonneg _)
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_ge he.1 he.2 (by norm_num)

def History (a : Data) (b : Setup) (χ₀ : ℝ) :=
  ∃ K > (0:ℝ), Uniform a χ₀ fun η χ u =>
    ∀ s ∈ Icc (-a.T) (finish a b η), ∀ X,
      Past a b η χ X s → ‖u s X‖ ≤ K*√η

theorem history (ha : a.Valid) (hc : 0 < χ₀) (hb : b.Valid a h₁)
    (hl : ClockExists a) (hw : RealWaves a b χ₀) : History a b χ₀ := by
  obtain ⟨K,hK,hk⟩ := before hb hw
  obtain ⟨B,hB,h⟩ := hl
  have hh := hb.1
  obtain ⟨_,M,_,hm,hu⟩ := Late.Wide.entranceLaw ha hc
    (B+b.h₀) (by positivity) 0 le_rfl b.h₀ hh
  refine ⟨max M (K+2*√a.M),lt_max_of_lt_left hm,?_⟩
  filter_upwards [eta_small,h,hk,hu] with η he h₀ h₂ h₃ χ hχ u hv s hs X hx
  obtain ⟨hp,ht⟩ := h₃.2 _ hχ
  rcases le_total s (entry a b η) with ht'|ht'
  · obtain ⟨A,hA⟩ := hp.1.exists
    have h₄ : |tStar a η-b.h₀| ≤ B+b.h₀ :=
      (abs_sub ..).trans (add_le_add h₀.2.2.1 (abs_of_pos hh).le)
    exact ((u s).norm_coe_le_norm X).trans
      (((ht u hv A hA _ h₄ le_rfl).1 s ⟨hs.1,ht'⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _)))
  exact (past_bound ⟨he.1,he.2.1⟩ hp hK.le (h₂ _ hχ _ hv) ⟨ht',hs.2⟩ hx).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _))

end Peak
end DelayedHopf
