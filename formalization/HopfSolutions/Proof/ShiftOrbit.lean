module

public import HopfSolutions.Proof.ShiftDerivatives

/-! Mixed trajectories on a common centre disk and the exchange of derivatives. -/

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

structure Orbit (a : Data) (η χ : ℝ) (X : Space) (z : ℂ) (S : Set ℂ)
    (m : ℕ) (r T K C M H A : ℝ) (U : ℂ → Jet) (Φ : ℂ → ℝ → Jet) : Prop where
  valid : a.Valid
  pos : 0 < η
  region : IsOpen S
  width : ∀ ξ ∈ S, ‖ξ‖ < a.σ/4
  move : ∀ ξ ∈ S, DifferentiableAt ℂ (Sweep.delta a η X) ξ
  data : ∀ ξ ∈ S, ∃ B, Gain 2 (U ξ) B
  sol : ∀ ξ ∈ S, Solution (model a η χ X z ξ) m r T K C M H A (U ξ) (Φ ξ)
  hol : ∀ t ∈ Icc 0 T, Hol S (fun w => Φ w t)


namespace Orbit
variable (o : Orbit a η χ X z S m r T K C M H A U Φ)
local notation "G₀" => (model a η χ X z ξ)
local notation "Y₀" => (Φ ξ)
local notation "V₀" => (speed G₀ m Y₀)
local notation "D₀" => (fun s => dz (fun w => Φ w s) ξ)
local notation "c₀" => (deriv (Sweep.delta a η X) ξ)
local notation "I₀" => (Icc 0 T)
include o

lemma smooth (hw : ξ ∈ S) :
    ∃ L ≥ (0:ℝ), ∀ t ∈ I₀, Bound (Y₀ t) L ∧ Bound (V₀ t) L := by
  obtain ⟨B,hb⟩ := o.data ξ hw
  exact (o.sol _ hw).regular hb (by intro i n hn; funext d; simp [model,coefficients,hn])
    (symbol_bound a η)

lemma rows (hw : ξ ∈ S) : Rows I₀ Y₀ V₀ := by
  obtain ⟨B,hb⟩ := o.data ξ hw
  exact (o.sol _ hw).rows hb (by intro i n hn; funext d; simp [model,coefficients,hn])
    (symbol_bound a η)

lemma speed_bound (hw : ξ ∈ S) (ht : t ∈ I₀) (i n d) :
    ‖V₀ t i n d‖ ≤ ‖Fast.symbol a η i n‖*(A/r^d) + (C*A+M*A^3+H)/r^d := by
  have h := o.sol _ hw
  have hp := h.path.budget _ ht
  have hh := h.load hp ht
  have hn := hp.nn
  have hk := (hh .direct).nn
  have hr := h.radius
  rw [speed,truncate]
  split
  case isFalse => rw [norm_zero]; positivity
  case isTrue hd =>
    rw [rhs]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_neg]
    apply add_le_add (mul_le_mul_of_nonneg_left (hp.point hr i n d) (norm_nonneg _))
    rw [le_div_iff₀ (pow_pos hr _)]
    exact (pnorm_point hr.le hd _).trans (by
      simpa only [Finset.sum_singleton,line,one_mul] using hh i {n})

lemma center_d (hw : ξ ∈ S) (ht : t ∈ I₀) (i n) (hd : d ≤ m) :
    HasDerivWithinAt (fun s => D₀ s i n d)
      (variation G₀ t (Y₀ t) (D₀ t) i n d + (η:ℂ)^3*c₀*Y₀ t i n d + dy (G₀).feed i n d)
      I₀ t := by
  have hv := Dependence.exchange (F := fun w s => Φ w s i n d)
    (G := fun w s => rhs (model a η χ X z w) s (Φ w s) i n d)
    o.region hw (convex_Icc _ _) ht (fun s hs => o.hol s hs i n d)
    (fun w h₁ _ h₂ => ((o.sol _ h₁).solves i n d hd).2 _ h₂)
    (K := ‖Fast.symbol a η i n‖*(A/r^d) + (C*A+M*A^3+H)/r^d)
    (fun w h₁ s h₂ => by
      have h := o.speed_bound h₁ h₂ i n d
      rwa [speed,truncate,ite_eq_left hd] at h)
  rw [(rhs_d o.valid (o.width _ hw) hw o.region (o.move _ hw).hasDerivAt (o.hol _ ht)
    (o.sol _ hw).radius (fun w h => (o.sol w h).path.budget _ ht) χ z t i n d).deriv] at hv
  exact hv

end Orbit

end Shift
end DelayedHopf
