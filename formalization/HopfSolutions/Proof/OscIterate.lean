module

public import HopfSolutions.Proof.OscTail

/-! Cauchy iteration on nested disks with an explicit finite depth. -/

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

structure Disk (S : Set ℂ) (U : ℂ → Jet) (m : ℕ) (r : ℝ) (z : ℂ)
    (R K M D ε : ℝ) : Prop where
  opened : IsOpen S
  hol : Hol S U
  within : closedBall z R ⊆ S
  radius : 0 ≤ r
  coeff : 0 ≤ K
  constant : 0 ≤ M
  coarse : 0 ≤ D
  small : 0 ≤ ε
  short : ∀ ξ ∈ closedBall z R, Short m (U ξ)
  bound : ∀ ξ ∈ closedBall z R, Shift.pair m r (U ξ) ≤ D
  center : ∀ ξ ∈ closedBall z R, ∀ i, ‖U ξ i 0 0‖ ≤ M
  derivative : ∀ ξ ∈ closedBall z R, Mass m r (K*Shift.pair m r (U ξ)+ε) (Shift.comm U ξ)

namespace Disk
variable (e : Disk S U m r z R K M D ε)
include e

lemma step (hh : 0 < h) (hz : dist ξ z+h ≤ R)
    (hb : ∀ w ∈ closedBall ξ h, Shift.pair m r (U w) ≤ A) (i) :
    tailNorm m r (U ξ i 0) ≤ r*(1/h+K)*A+r*ε := by
  have hs : closedBall ξ h ⊆ closedBall z R := closedBall_subset_closedBall' (by rwa [add_comm])
  have hw := hs (mem_closedBall_self hh.le)
  exact tail_step e.opened e.hol e.radius hh (hs.trans e.within) (e.short _ hw)
    hb e.coeff (e.derivative _ hw) i

lemma iterate (hh : 0 < h) (ht : θ = r*(1/h+K)) (hθ : θ ≤ 1/2)
    (j : ℕ) (ξ : ℂ) (hz : dist ξ z+j*h ≤ R) :
    Shift.pair m r (U ξ) ≤ 2*(M+r*ε)+θ^j*D := by
  have he := mul_nonneg e.radius e.small
  have hm := e.constant
  have hp : 0 ≤ θ := ht.symm ▸ mul_nonneg e.radius (add_nonneg (by positivity) e.coeff)
  induction j generalizing ξ with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hz
    rw [pow_zero,one_mul]
    exact (e.bound _ hz).trans (le_add_of_nonneg_left (by positivity))
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hz
    have hs : dist ξ z + h ≤ R := by linarith only [hz,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hh.le]
    have hb (w) (hw : w ∈ closedBall ξ h) : Shift.pair m r (U w) ≤ 2*(M+r*ε)+θ^j*D := by
      apply ih
      linarith only [hz,dist_triangle w ξ z,mem_closedBall.mp hw]
    have h₁ (i : Channel) : pnorm m r (U ξ i 0) ≤ 2*(M+r*ε)+θ^(j+1)*D := by
      rw [norm_split]
      apply (add_le_add (e.center ξ (mem_closedBall.mpr (by linarith only [hs,hh])) i)
        (e.step hh hs hb i)).trans
      rw [← ht,pow_succ]
      linarith only [mul_le_mul_of_nonneg_right hθ (add_nonneg hm he)]
    exact max_le (h₁ _) (h₁ _)

lemma tail (hh : 0 < h) (ht : θ = r*(1/h+K)) (hθ : θ ≤ 1/2)
    (j : ℕ) (hz : ((j:ℝ)+1)*h ≤ R) (i) :
    tailNorm m r (U z i 0) ≤ θ*(2*(M+r*ε)+θ^j*D)+r*ε := by
  rw [ht]
  apply e.step hh
  · rw [dist_self]
    linarith only [hz,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hh.le]
  intro ξ hξ
  exact e.iterate hh rfl (ht ▸ hθ) j ξ (by linarith only [hz,mem_closedBall.mp hξ])

end Disk

end Oscillation
end DelayedHopf
