module

public import HopfSolutions.Proof.SatJoin

/-! Physical readout of a bounded jet and of its mean Taylor polynomial. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Saturate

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

lemma center_diff (hr : 0 < r) (hd : Budget m r D (P-single ζ)) (hz : |Z| ≤ r) (N₀ X) :
    ‖Patch.draw m N₀ X P Z - ζ‖ ≤ D := by
  have hh := Patch.draw_bound hr hz hd N₀ X
  have he : Patch.draw m N₀ X (single ζ) Z = ζ := by
    rw [Patch.finite (single_kept (S := {0}) (by simp) m ζ)]
    simp [Patch.partialSum,Rebuild.item,Rebuild.eval,line,single_zero,Taylor.flat,Channel.coeff]
  have hv : line P .direct = line (P-single ζ) .direct + line (single ζ) .direct := by
    funext d n
    simp [line]
  rw [Patch.draw,hv,Rebuild.value_add (hd.lines hr .direct)
    ((single_budget m r ζ).lines hr .direct),← Patch.draw,← Patch.draw,he,add_sub_cancel_right]
  exact hh

lemma polynomial (hr : 0 ≤ r) (hk : Kept S m P) (hs : 0 ∈ S)
    (hz : |Z| ≤ r) (N₀ X) :
    ‖Patch.draw m N₀ X P Z - Rebuild.eval m Z (P .direct 0)‖ ≤ high S m r P := by
  rw [Patch.finite hk,Patch.partialSum,← Finset.add_sum_erase _ _ hs]
  simp only [Rebuild.item,Rebuild.phase_zero,one_mul,line,add_sub_cancel_left]
  apply (norm_sum_le ..).trans
  apply le_trans _ (part_sum hr P .direct m (S.erase 0))
  exact Finset.sum_le_sum fun n _ => (Patch.item_le hz m N₀ X P n).trans
    (le_mul_of_one_le_left (pnorm_nn hr ..) (freq_one n))

lemma draw_center (hr : 0 ≤ r) (hk : Kept S m P) (hs : 0 ∈ S) (N₀ X) :
    ‖Patch.draw m N₀ X P 0 - Spin.center P‖ ≤ high S m r P := by
  have hz : Rebuild.eval m 0 (P .direct 0) = P .direct 0 0 := by
    rw [Rebuild.eval,Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp
    intro d _ hd
    simp [zero_pow hd]
  simpa only [Spin.center,hz] using
    polynomial hr hk hs (by simpa : |(0:ℝ)| ≤ r) N₀ X

def Traced (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (X : Space)
    (U : ℝ → Jet) (T ε : ℝ) :=
  ∀ t ∈ Icc 0 T, ∀ Z : ℝ, |Z| ≤ width η/4 →
    ‖u (fromVertex a b η χ X t) (X+(Z:Space)) -
      Patch.draw (smallDegree η) (N a η) X (U t) Z‖ ≤ ε


lemma Traced.at_origin (ht : Traced a b η χ u X U T ε) (he : 0 < η)
    (hs : t ∈ Icc 0 T) : ‖u (s₁ t) X - V₁ t 0‖ ≤ ε := by
  simpa using
    ht t hs 0 (by rw [abs_zero]; exact (div_pos (width_pos he) (by norm_num)).le)

lemma Traced.amplifying (ht : Traced a b η χ u X U T ε)
    (he : 0 < η) (hs : t ∈ Icc 0 T)
    (hd : Budget m₁ r₁ D (U t - single ζ)) :
    ‖u (s₁ t) X - ζ‖ ≤ ε+D := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (V₁ t 0) _).trans
  exact add_le_add (ht.at_origin he hs)
    (center_diff (width_pos he) hd (by simpa using (width_pos he).le : |(0:ℝ)| ≤ r₁) _ _)

lemma Traced.saturated (ht : Traced a b η χ u X U T ε)
    (he : 0 < η) (hs : t ∈ Icc 0 T) (hk : Kept S m₁ (U t)) (hz : 0 ∈ S) :
    ‖u (s₁ t) X - Spin.center (U t)‖ ≤ ε + high S m₁ r₁ (U t) :=
  (norm_sub_le_norm_sub_add_norm_sub _ (V₁ t 0) _).trans
    (add_le_add (ht.at_origin he hs) (draw_center (width_pos he).le hk hz _ _))

end Saturate
end DelayedHopf
