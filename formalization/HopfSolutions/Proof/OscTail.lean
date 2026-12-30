module

public import HopfSolutions.Proof.ShiftReflection

/-! Recovering the nonconstant coefficients from the spatial derivative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Oscillation

open Tracks Spectral Passage Growth Dependence Shift
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j l₀ : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

open Metric
variable {ρ ν θ h G₁ τ : ℝ}

def tailNorm (m : ℕ) (r : ℝ) (f : ℕ → ℂ) :=
  ∑ d ∈ Finset.Icc 1 m, ‖f d‖*r^d

lemma split_range (m : ℕ) : Finset.range (m+1) = insert 0 (Finset.Icc 1 m) := by
  ext d
  simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Icc]
  omega

lemma norm_split (m r f) : pnorm m r f = ‖f 0‖ + tailNorm m r f := by
  rw [pnorm,split_range,Finset.sum_insert (by simp),pow_zero,mul_one]
  rfl

lemma tail_nn (hr : 0 ≤ r) (m f) : 0 ≤ tailNorm m r f :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma tail_le (hr : 0 ≤ r) (hh : f (m+1) = 0) :
    tailNorm m r f ≤ r * pnorm m r (gradient f) := by
  rw [gradient_id hh,moment,split_range,Finset.sum_insert (by simp),Nat.cast_zero,
    zero_mul,zero_mul,zero_add]
  apply Finset.sum_le_sum
  intro d hd
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
  apply le_mul_of_one_le_left (norm_nonneg _)
  exact_mod_cast (Finset.mem_Icc.mp hd).1

lemma variation_eq (η : ℝ) (P : Jet) (Y : ℝ → Jet) :
    DelayedHopf.variation η P Y =
      tailNorm (smallDegree η) (Fast.width η) (Fast.mismatch η P (Y 0) .direct) +
      tailNorm (smallDegree η) (Fast.width η) (Fast.mismatch η P (Y 0) .reflected) := by
  simp only [DelayedHopf.variation,tailNorm,Fast.mismatch,Fast.width,add_mul,Finset.sum_add_distrib]
  rfl

lemma pnorm_dz (ho : IsOpen S) (hu : Hol S U) (hr : 0 ≤ r) (hh : 0 < h)
    (hs : closedBall ξ h ⊆ S)
    (hb : ∀ w ∈ closedBall ξ h, Shift.pair m r (U w) ≤ M) (i) :
    pnorm m r (dz U ξ i 0) ≤ M/h :=
  cauchy_pnorm (F := fun w => U w i 0) hh hr
    (fun d _ hw => (hu i 0 d).analyticOnNhd ho _ (hs hw))
    (fun _ hw => (Shift.pair_le _ _ _ i).trans (hb _ hw))

lemma tail_step (ho : IsOpen S) (hu : Hol S U) (hr : 0 ≤ r) (hh : 0 < h)
    (hs : closedBall ξ h ⊆ S) (hp : Short m (U ξ))
    (hb : ∀ w ∈ closedBall ξ h, Shift.pair m r (U w) ≤ M) (hk : 0 ≤ K)
    (he : Mass m r (K*Shift.pair m r (U ξ)+ε) (comm U ξ)) (i) :
    tailNorm m r (U ξ i 0) ≤ r*(1/h+K)*M+r*ε := by
  apply (tail_le hr (hp i 0 _ (Nat.lt_succ_self _))).trans
  have h₁ := pnorm_dz ho hu hr hh hs hb i
  have h₂ := (he.mode i 0).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hb ξ (mem_closedBall_self hh.le)) hk) le_rfl)
  have ht : gradient (U ξ i 0) = dz U ξ i 0 - comm U ξ i 0 := by
    rw [Shift.comm,Pi.sub_apply,Pi.sub_apply,sub_sub_cancel]
    rfl
  rw [ht]
  exact (mul_le_mul_of_nonneg_left ((Shift.norm_sub hr ..).trans (add_le_add h₁ h₂)) hr).trans_eq
    (by ring)

end Oscillation
end DelayedHopf
