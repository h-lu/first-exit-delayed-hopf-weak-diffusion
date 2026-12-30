module

public import HopfSolutions.Proof.ShiftBound

/-! Control at the last degree using twice the eventual comparison radius. -/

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

lemma isolated (_hr : 0 ≤ r) (ha : 0 ≤ A) (hp : ∀ i n, n ≠ 0 → P i n = 0)
    (hz : ∀ i, pnorm m r (P i 0) ≤ A) : Control m r freq P A := by
  intro i S
  change ∑ n ∈ S, freq n * pnorm m r (P i n) ≤ _
  have hh (n) (hn : n ≠ 0) : freq n * pnorm m r (P i n) = 0 := by
    simp [hp i n hn,pnorm]
  by_cases hs : (0:ℤ) ∈ S
  · rw [Finset.sum_eq_single_of_mem 0 hs (fun n _ => hh n),show freq 0 = 1 by simp [freq],
      one_mul]
    exact hz i
  rw [Finset.sum_eq_zero (fun n hn => hh n (fun h => hs (h ▸ hn)))]
  exact ha

lemma enlarge (hp : Fast.Budget m r A P) : Fast.Budget (m+1) r A P := by
  refine ⟨fun i n d hd => hp.cut i n d (by omega),fun i S => ?_⟩
  apply le_trans _ (hp.bound i S)
  apply Finset.sum_le_sum
  intro n _
  simp [line,pnorm,Finset.sum_range_succ,hp.cut i n _ (Nat.lt_succ_self m)]

lemma extra_control (ha : a.Valid) (hξ : ‖ξ‖ ≤ a.σ/4) (hr : r ∈ Ioc 0 (a.σ/8))
    (hp : Fast.Budget m r A P) (η χ : ℝ) (X : Space) (z : ℂ)
    (hM : 0 ≤ M) (hf : ∀ i, ‖(model a η χ X z ξ).factor i‖ ≤ M) :
    Control (m+1) r freq (extraLoad (model a η χ X z ξ) P)
      (M*A^3+η^2*Fast.forcingCost a) := by
  let G₁ := model a η χ X z ξ
  apply Fast.add_control hr.1.le freq_one
  · have hc := cubic_est (hp.lines hr.1) hr.1 (enlarge hp).bound
    apply Fast.scale_control hc hM
    intro i n
    rw [Fast.System.react,pnorm_scale,mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hf i) (pnorm_nn hr.1.le _ _))
      (freq_pos n).le
  apply isolated hr.1.le (mul_nonneg (sq_nonneg _) (Fast.forcing_pos ha).le)
  · intro i n hn
    funext d
    simp [model,coefficients,hn]
  intro i
  have he : G₁.feed i 0 = (η:ℂ)^2 • Modulated.supply a X ξ i := by
    funext d
    simp [G₁,model,coefficients]
  change pnorm (m+1) r (G₁.feed i 0) ≤ _
  rw [he,pnorm_scale,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_left (Modulated.supply_size ha hξ ⟨hr.1.le,hr.2⟩ X i _)
    (sq_nonneg _)

def edgeCost (a : Data) (m : ℕ) (r η M A : ℝ) :=
  (1/2:ℝ)^m * (((m:ℝ)+1)/r*(M*A^3+η^2*Fast.forcingCost a))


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

lemma edge_mass (hw : ξ ∈ S) (hr : r ≤ a.σ/8) (ht : t ∈ I₀) :
    Mass m (r/2) (edgeCost a m r η M A) (edge m (extraLoad G₀ (Y₀ t))) := by
  have h := o.sol _ hw
  exact mass (half_pos h.radius).le (extra h.radius (Fast.cut_control h.radius.le
    (extra_control o.valid (o.width ξ hw).le ⟨h.radius,hr⟩ (h.path.budget _ ht)
      η χ X z h.cubic h.factor)))
end Orbit

end Shift
end DelayedHopf
