module

public import HopfSolutions.Proof.ShiftEnvelope

/-! Boundedness and boundary identities of the differentiated mixed trajectory. -/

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

lemma bound_mass (hr : 0 ≤ r) (hp : Bound P A) (hm : Short m P) :
    Mass m r (A*volumeCost m r*Cells.totalMass) P := by
  have hA := hp.nn
  have hv := volume_nn m hr
  refine ⟨hm,fun i S => le_trans ?_ (mul_le_mul_of_nonneg_left
    (Cells.sqTail_sum.sum_le_tsum S (fun _ _ => (Cells.sqTail_pos _).le))
    (mul_nonneg hA hv))⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => by
    simpa only [pow_zero,line] using gain_norm hr (gain_zero.mpr hp) m i n

lemma Mass.sub (hr : 0 ≤ r) (hp : Mass m r A P) (hq : Mass m r B Q) :
    Mass m r (A+B) (P-Q) := by
  simpa only [norm_neg,norm_one,one_mul,neg_one_smul,← sub_eq_add_neg] using
    hp.add hr (hq.smul (-1))

lemma dz_sub (hu : Hol S U) (hv : Hol S W) (ho : IsOpen S) (hw : ξ ∈ S) :
    dz (fun w => U w-W w) ξ = dz U ξ-dz W ξ := by
  funext i n d
  exact ((hu.at_point ho hw i n d).sub (hv.at_point ho hw i n d)).deriv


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

lemma bounded (hw : ξ ∈ S) :
    ∃ L ≥ (0:ℝ), ∀ t ∈ I₀, Mass m r L (R₀ t) := by
  have h := o.sol _ hw
  obtain ⟨L,hL,hl⟩ := o.smooth hw
  obtain ⟨R,hR,hb⟩ := Metric.isOpen_iff.mp o.region ξ hw
  let D := A/(R/2) + m/r*A + ‖c₀/η‖*(L*volumeCost m r*Cells.totalMass)
  have hd (t) (ht : t ∈ I₀) : Mass m r D (R₀ t) := by
    have h₁ := mass h.radius.le (o.dz_budget hw (half_pos hR)
      ((Metric.closedBall_subset_ball (half_lt_self hR)).trans hb) ht)
    have h₂ := mass h.radius.le (dy_budget h.radius (h.path.budget t ht))
    have h₃ := bound_mass h.radius.le (hl _ ht).2 (short_trunc m _)
    exact (h₁.sub h.radius.le h₂).sub h.radius.le (h₃.smul _)
  exact ⟨D,(hd _ (left_mem_Icc.mpr h.time)).nn,hd⟩

lemma at_start (hw : ξ ∈ S) (hu : Short m (U ξ)) (hn : n ≠ 0) (i d) :
    Y₀ 0 i n d = U ξ i n d := by
  have h := o.sol _ hw
  by_cases hd : d ≤ m
  · simpa only [Fast.start,datum,ite_eq_right hn] using (h.solves i n d hd).1
  rw [(h.path.budget _ (left_mem_Icc.mpr h.time)).cut i n d (not_le.mp hd),
    hu i n d (not_le.mp hd)]

lemma at_end (hw : ξ ∈ S) (i d) : Y₀ T i 0 d = 0 := by
  have h := o.sol _ hw
  by_cases hd : d ≤ m
  · simpa [Fast.start,datum] using (h.solves i 0 d hd).1
  exact (h.path.budget _ (right_mem_Icc.mpr h.time)).cut i 0 d (not_le.mp hd)

lemma end_value (hw : ξ ∈ S) (i) :
    R₀ T i 0 = -(c₀/η) • V₀ T i 0 := by
  funext d
  have he : (fun w => Φ w T i 0 d) =ᶠ[𝓝 ξ] (fun _ => (0:ℂ)) :=
    (o.region.eventually_mem hw).mono fun _ h => o.at_end h i d
  simp only [residual,Pi.sub_apply,Pi.smul_apply,dz,he.deriv_eq,deriv_const',dy,gradient,
    o.at_end hw,mul_zero,sub_zero,zero_sub,neg_smul]

lemma end_bound (hw : ξ ∈ S) (i) :
    pnorm m r (R₀ T i 0) ≤ ‖c₀/η‖*(C*A+M*A^3+H) := by
  have h := o.sol _ hw
  have ht := right_mem_Icc.mpr h.time
  rw [o.end_value hw,pnorm_scale,norm_neg]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hl := h.load (h.path.budget T ht) ht i {0}
  simp only [Finset.sum_singleton,line,one_mul] at hl
  apply le_trans _ hl
  apply pnorm_le h.radius.le
  intro d hd
  simp [speed,truncate,hd,rhs,o.at_end hw]

end Orbit

end Shift
end DelayedHopf
