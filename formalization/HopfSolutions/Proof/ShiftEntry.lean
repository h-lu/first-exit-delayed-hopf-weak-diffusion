module

public import HopfSolutions.Proof.ShiftJump

/-! Initial residual of the mixed problem in terms of the zero-mode mismatch. -/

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

def firstError (a : Data) (η χ : ℝ) (X : Space) (z ξ : ℂ) (m : ℕ) (U : ℂ → Jet) :=
  diff a η χ X ξ (deriv (Sweep.delta a η X) ξ)
    (Initial.sectionTime a η (z+Sweep.delta a η X ξ)) m U

def comm (U : ℂ → Jet) (ξ : ℂ) := dz U ξ-dy (U ξ)

lemma first_eq (a η χ X z ξ m U) :
    firstError a η χ X z ξ m U = comm U ξ -
      (deriv (Sweep.delta a η X) ξ/η) • truncate m
        (rhs (model a η χ X z ξ) 0 (U ξ)) := by
  have hh : rhs (model a η χ X z ξ) 0 (U ξ) =
      Modulated.rhs a η χ X ξ (Initial.sectionTime a η (z+Sweep.delta a η X ξ)) (U ξ) := by
    funext i n d
    rw [model_rhs,Complex.ofReal_zero,mul_zero,add_zero]
  rw [hh]
  rfl

lemma heat_bound (a η χ X z ξ i) : ‖(model a η χ X z ξ).heat i 0‖ ≤ ‖a.Λ‖ := by
  simp only [model,coefficients,Fast.symbol_zero,norm_neg,Scaled.coeff_abs,le_refl]

lemma narrow (hr : 0 < r) (hp : Fast.Budget m (2*r) A P) : Fast.Budget m r A P :=
  ⟨hp.cut,Fast.narrow_control le_rfl ⟨hr.le,by linarith⟩ hp.bound⟩


namespace Orbit
variable (o : Orbit a η χ X z S m (2*r) T K C M H A U Φ)
local notation "G₀" => (model a η χ X z ξ)
local notation "Y₀" => (Φ ξ)
local notation "V₀" => (speed G₀ m Y₀)
local notation "D₀" => (fun s => dz (fun w => Φ w s) ξ)
local notation "c₀" => (deriv (Sweep.delta a η X) ξ)
local notation "I₀" => (Icc 0 T)
local notation "R₀" => (residual a η χ X z m Φ ξ)
include o

lemma entry_eq (hw : ξ ∈ S) (hu : Hol S U) :
    comm (jump U Φ) ξ + R₀ 0 = firstError a η χ X z ξ m U +
      (c₀/η) • (truncate m (rhs G₀ 0 (U ξ)) - truncate m (rhs G₀ 0 (Y₀ 0))) := by
  have h₀ := o.hol 0 (left_mem_Icc.mpr (o.sol _ hw).time)
  rw [first_eq,comm,comm,show jump U Φ = (fun w => U w-Φ w 0) from rfl,
    dz_sub hu h₀ o.region hw,dy_sub,smul_sub,residual,speed]
  abel

lemma entry_bound (hw : ξ ∈ S) (hu : Hol S U) (hp : Fast.Budget m r A (U ξ))
    (hc : Conditions G₀ m r T K C M H)
    (hd : Mass m r D (firstError a η χ X z ξ m U)) :
    Mass m r (D+‖c₀/η‖*(price a C M A * pair m r (jump U Φ ξ)))
      (comm (jump U Φ) ξ + R₀ 0) := by
  have hv := narrow hc.radius ((o.sol _ hw).path.budget _ (left_mem_Icc.mpr hc.time))
  rw [o.entry_eq hw hu]
  exact hd.add hc.radius.le ((rhs_change hc (heat_bound a η χ X z ξ) hp hv
    (o.jump_budget hw hp.cut hc.radius.le) (o.jump_zero hw hp.cut)).smul _)

lemma initial_modes (hw : ξ ∈ S) (hu : ∀ w ∈ S, Short m (U w))
    (hb : Mass m r B (comm (jump U Φ) ξ + R₀ 0)) (i) (J₀ : Finset ℤ) (hJ : 0 ∉ J₀) :
    ∑ n ∈ J₀, pnorm m r (R₀ 0 i n) ≤ B := by
  apply le_trans _ (hb.bound i J₀)
  apply Finset.sum_le_sum
  intro n hn
  have hh := o.jump_derivative hw hu i n (fun he => hJ (he ▸ hn))
  change _ ≤ 1 * pnorm m r ((comm (jump U Φ) ξ + R₀ 0) i n)
  rw [one_mul,Pi.add_apply,Pi.add_apply,comm,hh,zero_add]

end Orbit

end Shift
end DelayedHopf
