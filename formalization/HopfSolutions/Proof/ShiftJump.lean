module

public import HopfSolutions.Proof.ShiftEdge

/-! The initial mismatch enters only through the zero harmonic. -/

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
variable {Φ : ℂ → ℝ → Jet}

lemma cut_mass (hr : 0 ≤ r) (hp : Control m r (fun _ => 1) P A) :
    Mass m r A (truncate m P) := by
  refine ⟨short_trunc m _,fun i T => le_trans ?_ (hp i T)⟩
  apply Finset.sum_le_sum
  intro n _
  rw [one_mul,one_mul]
  exact pnorm_le hr (fun d hd => by simp [line,truncate,hd])

lemma cut_sub (m : ℕ) (P Q : Jet) : truncate m (P-Q) = truncate m P - truncate m Q := by
  funext i n d
  by_cases hd : d ≤ m <;> simp [truncate,hd]

def price (a : Data) (C M A : ℝ) := ‖a.Λ‖+C+M*(3*A^2)

lemma rhs_change (h : Conditions G₁ m r T K C M H)
    (hh : ∀ i, ‖G₁.heat i 0‖ ≤ ‖a.Λ‖)
    (hp : Fast.Budget m r A P) (hq : Fast.Budget m r A Q)
    (hw : Fast.Budget m r B (P-Q)) (hn : ∀ i n, n ≠ 0 → (P-Q) i n = 0) :
    Mass m r (price a C M A * B)
      (truncate m (rhs G₁ 0 P)-truncate m (rhs G₁ 0 Q)) := by
  let R : Jet := fun i n => (-G₁.heat i n) • (P-Q) i n
  have hR : Control m r (fun _ => 1) R (‖a.Λ‖*B) := by
    apply Fast.scale_control hw.bound (norm_nonneg _)
    intro i n
    by_cases h₀ : n = 0
    · subst n
      simp only [R,pnorm_scale,norm_neg,one_mul,show freq 0 = 1 by simp [freq]]
      exact mul_le_mul_of_nonneg_right (hh i) (pnorm_nn h.radius.le _ _)
    rw [show R i n = 0 by unfold R; rw [hn i n h₀,smul_zero],hn i n h₀]
    simp [pnorm]
  have h₁ := Fast.System.lin_bound h.radius h.drift hw (h.cost 0 (left_mem_Icc.mpr h.time))
  have h₂ := Fast.System.react_bound h.radius.le h.cubic h.factor (cubic_diff h.radius hp hq hw)
  have he : rhs G₁ 0 P - rhs G₁ 0 Q = R +
      (G₁.lin 0 (P-Q) + G₁.react (cubic P - cubic Q)) := by
    rw [← Fast.System.load_sub]
    funext i n d
    simp only [rhs,R,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [← cut_sub,he,price,show (‖a.Λ‖+C+M*(3*A^2))*B =
    ‖a.Λ‖*B+(C*B+M*(3*A^2*B)) by ring]
  exact cut_mass h.radius.le (Fast.add_control h.radius.le (fun _ => le_rfl) hR
    (Fast.add_control h.radius.le (fun _ => le_rfl) h₁ h₂))

def jump (U : ℂ → Jet) (Φ : ℂ → ℝ → Jet) (ξ : ℂ) := U ξ - Φ ξ 0

def pair (m : ℕ) (r : ℝ) (P : Jet) :=
  max (pnorm m r (P .direct 0)) (pnorm m r (P .reflected 0))

lemma pair_nn (hr : 0 ≤ r) (m P) : 0 ≤ pair m r P :=
  le_max_of_le_left (pnorm_nn hr _ _)

lemma pair_le (m r P i) : pnorm m r (P i 0) ≤ pair m r P := by
  cases i
  · exact le_max_left ..
  exact le_max_right ..


namespace Orbit
variable (o : Orbit a η χ X z S m r T K C M H A U Φ)
local notation "G₀" => (model a η χ X z ξ)
local notation "Y₀" => (Φ ξ)
local notation "V₀" => (speed G₀ m Y₀)
local notation "D₀" => (fun s => dz (fun w => Φ w s) ξ)
local notation "c₀" => (deriv (Sweep.delta a η X) ξ)
local notation "I₀" => (Icc 0 T)
local notation "R₀" => (residual a η χ X z m Φ ξ)
include o

lemma jump_zero (hw : ξ ∈ S) (hu : Short m (U ξ)) (i n) (hn : n ≠ 0) :
    jump U Φ ξ i n = 0 := by
  funext d
  simp [jump,o.at_start hw hu hn]

lemma jump_budget (hw : ξ ∈ S) (hu : Short m (U ξ)) (hr : 0 ≤ R) :
    Fast.Budget m R (pair m R (jump U Φ ξ)) (jump U Φ ξ) := by
  have h := o.sol _ hw
  refine ⟨?_,isolated hr (pair_nn hr ..) (o.jump_zero hw hu) (fun i => pair_le _ _ _ i)⟩
  intro i n d hd
  simp only [jump,Pi.sub_apply,hu i n d hd,(h.path.budget _ (left_mem_Icc.mpr h.time)).cut i n d hd,
    sub_zero]

lemma jump_derivative (hw : ξ ∈ S) (hu : ∀ w ∈ S, Short m (U w)) (i n) (hn : n ≠ 0) :
    (dz (jump U Φ) ξ - dy (jump U Φ ξ)) i n = 0 := by
  funext d
  have he : (fun w => jump U Φ w i n d) =ᶠ[𝓝 ξ] fun _ => (0:ℂ) :=
    (o.region.eventually_mem hw).mono fun _ h => congrFun (o.jump_zero h (hu _ h) i n hn) d
  simp [dz,he.deriv_eq,dy,o.jump_zero hw (hu _ hw) i n hn,gradient]

end Orbit

end Shift
end DelayedHopf
