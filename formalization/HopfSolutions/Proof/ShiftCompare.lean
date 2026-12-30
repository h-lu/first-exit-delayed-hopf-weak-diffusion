module

public import HopfSolutions.Proof.ShiftEntry

/-! The derivative estimate for the initial zero-mode mismatch at half the working radius. -/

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

def margin (a : Data) := a.p/8

lemma margin_pos (ha : a.Valid) : 0 < margin a := div_pos ha.p_pos (by norm_num)

lemma forward_rate (ha : a.Valid) (h : Heat (Fast.symbol a η) (heatCost a))
    (hc : C ≤ margin a/2) (i) (hn : n ≠ 0) :
    -(Fast.symbol a η i n).re + C*freq n ≤ margin a := by
  have hr := margin_pos ha
  have hf := freq_one n
  by_cases hh : freq n ≤ 2
  · linarith only [mul_le_mul hc hh (freq_pos n).le (half_pos hr).le,h.stable i n hn]
  have hp : 0 < heatCost a := zero_lt_one.trans_le h.one
  have hk : margin a * heatCost a = 1 := by
    unfold margin heatCost
    field_simp [ha.p_pos.ne']
  have h₁ := (mul_le_mul_of_nonneg_left (h.gap i n (not_le.mp hh)) hr.le)
  rw [← mul_assoc,hk,one_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (le_self_pow₀ hf (by decide : (2:ℕ) ≠ 0)) hr.le
  linarith only [h₁,h₂,hr,mul_le_mul_of_nonneg_right (hc.trans (half_le_self hr.le)) (freq_pos n).le]

lemma backward_rate (ha : a.Valid) (hc : C ≤ margin a/2) (η : ℝ) (i) :
    (Fast.symbol a η i 0).re + C*freq 0 ≤ -3*margin a := by
  have h : (Fast.symbol a η i 0).re = -a.p := by
    cases i <;> simp [Fast.symbol_zero,Channel.coeff,Data.Λ]
  rw [h,show freq 0 = 1 by simp [freq]]
  unfold margin at *
  linarith only [hc,ha.p_pos]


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

lemma couple (hw : ξ ∈ S) (hu : ∀ w ∈ S, Short m (U w))
    (hc : Conditions G₀ m r T (heatCost a) C M H)
    (h₁ : C ≤ margin a/2) (h₂ : M*(3*A^2) ≤ margin a/8)
    (hr : 2*r ≤ a.σ/8)
    (hb : Mass m r B (comm (jump U Φ) ξ + R₀ 0))
    (he : edgeCost a m (2*r) η M A ≤ margin a*B)
    (ht : ‖c₀/η‖*(C*A+M*A^3+H) ≤ B*weight (margin a) T) :
    Coupled G₀ m r T C M A (margin a) B Y₀ R₀
      (fun t => edge m (extraLoad G₀ (Y₀ t))) := by
  have h := o.sol _ hw
  have hsub : r ∈ Icc 0 (2*r) := ⟨hc.radius.le,by linarith [hc.radius]⟩
  refine ⟨margin_pos o.valid,hc.radius,hb.nn,hc.cubic,hc.factor,h₂,hc.cost,
    fun i _ hn => forward_rate o.valid hc.heat h₁ i hn,backward_rate o.valid h₁ η,
    fun _ hs => narrow hc.radius (h.path.budget _ hs),o.cont hw,?_,?_,
    fun _ hs i n _ hd => o.equation hw hs i n hd,o.initial_modes hw hu hb,?_⟩
  · obtain ⟨L,hL,hl⟩ := o.bounded hw
    exact ⟨L,hL,fun _ ht' => Mass.narrow hsub (hl _ ht')⟩
  · intro t hs
    have hh := (o.edge_mass hw hr hs).le he
    rw [mul_div_cancel_left₀ r (by norm_num : (2:ℝ) ≠ 0)] at hh
    exact hh.bound
  intro i
  exact (pnorm_mono _ _ hsub.1 hsub.2).trans ((o.end_bound hw i).trans ht)

lemma compare (hw : ξ ∈ S) (hu : ∀ w ∈ S, Short m (U w))
    (hc : Conditions G₀ m r T (heatCost a) C M H)
    (h₁ : C ≤ margin a/2) (h₂ : M*(3*A^2) ≤ margin a/8)
    (hr : 2*r ≤ a.σ/8)
    (hb : Mass m r B (comm (jump U Φ) ξ + R₀ 0))
    (he : edgeCost a m (2*r) η M A ≤ margin a*B)
    (ht : ‖c₀/η‖*(C*A+M*A^3+H) ≤ B*weight (margin a) T) :
    Mass m r (5*B) (comm (jump U Φ) ξ) := by
  have h := o.couple hw hu hc h₁ h₂ hr hb he ht
  have hh := hb.sub hc.radius.le (h.initial hc.time)
  rwa [add_sub_cancel_right,show B+4*B=5*B by ring] at hh
end Orbit

end Shift
end DelayedHopf
