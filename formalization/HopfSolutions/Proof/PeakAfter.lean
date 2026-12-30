module

public import HopfSolutions.Proof.PeakBefore

/-! Coverage after the reference crossing without a lower bound on the initial seed. -/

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


lemma reaches (ht : 0 ≤ T) (hu : y ≤ v)
    (hv : v ≤ Logistic.ray p y T) :
    ∃ x ∈ Icc 0 T, Logistic.ray p y x = v := by
  have hc : Continuous (Logistic.ray p y) :=
    continuous_iff_continuousAt.mpr fun t => (Logistic.ray_deriv ..).continuousAt
  exact intermediate_value_Icc ht hc.continuousOn ⟨by simpa [Logistic.ray],hv⟩

lemma after (g₂ : Linked a b η χ u X V₀ K M v α x T 2)
    (hx : X₀) (ht : x ≤ T) (hd : 0 < δ)
    (hε : C₄*ε₁ ≤ δ/3) : Q₁ := by
  have hh := g₂.late hx hε ⟨ht,le_rfl⟩
  obtain ⟨S,U,gs,_,_⟩ := g₂
  have h := gs.input
  have hp := h.valid.plateau_pos h.small.1
  have hm := Logistic.mem hp b χ u .mixed (height₁ T) X
  exact saturated h.small hp gs.small.cap ⟨hm.1,hm.2.le⟩ hd hh.2

def Suitable (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (X : Space)
    (V₀ : Variations) (M v α T : ℝ) :=
  let y := ‖(signal a b η χ u X).1‖
  V₀ η χ u X ≤ M*η^α*y ∧ 0 < y ∨
    ∃ A > (0:ℝ), y ≤ A ∧ V₀ η χ u X ≤ M*η^α*A ∧
      (η^(8/3:ℝ)*A)^2 ≤ η^α ∧ Logistic.ray a.p (η^(8/3:ℝ)*A) T ≤ v

lemma usable_drive (he : η ∈ Ioc 0 1) (hα : α ∈ Ioc 0 (1/4))
    (hk : a₁*A₂ ≤ √η) (hv : v ≤ 1)
    (ht : T ∈ Icc 0 T₀) (hh : Suitable a b η χ u X V₀ M v α T)
    (hw : w₂ T ≤ v) :
    ∃ A, Drive a b η χ u X V₀ M α A T := by
  rcases hh with ⟨hm,hp⟩|⟨A,ha,hl,hm,hq,hu⟩
  · have hη := he.1
    refine ⟨A₂,hp,le_rfl,hm,?_,ht,hw.trans hv⟩
    apply (pow_le_pow_left₀ (by positivity) hk 2).trans
    rw [Real.sq_sqrt he.1.le]
    exact (Fast.eta_sqrt he).trans (Spin.hierarchy he hα).2.1
  exact ⟨A,ha,hl,hm,hq,ht,hu.trans hv⟩

lemma suitable_high (he : 0 < η) (hh : Suitable a b η χ u X V₀ M v α T)
    (hw : v < w₂ T) : hD := by
  rcases hh with ⟨hm,_⟩|⟨A,_,hl,_,_,hu⟩
  · exact hm
  exact False.elim (hw.not_ge ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ a₁)) (Real.exp_pos _).le).trans hu))

end Peak
end DelayedHopf
