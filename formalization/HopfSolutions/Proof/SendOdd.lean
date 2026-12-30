module

public import HopfSolutions.Proof.SendEstimate

/-! Rewriting the odd model error in the radius of the enlarged plane. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample} {ζ : ι → ℂ} {q : Bool}

open Hyperbolic

def diag0 (a : Data) (o : Sample) (z : ℂ) (i : Channel) (n : ℤ) :=
  if |n| = 1 then (Real.sqrt o.η:ℂ) * diagonal a o.η o.χ o.X
    (o.η*(z/a.Λ)) i (signAt i n) else 0

lemma diag_eq (h : o.Valid a b) (hz : 0 < z.re) (i n) :
    diag0 a o z i n / rotate a o.r o.t true i n = nominal a o.χ z i n := by
  by_cases hn : |n| = 1
  · rcases lane_cases hn i with rfl|rfl <;>
      rw [diag0,ite_eq_left (lane_abs ..),sign_lane,nominal_at h hz]
  simp [diag0,nominal,hn]

def oddPrice (K C η u : ℝ) :=
  K / u^(3/2:ℝ) + 4*(C / Real.sqrt u * (cube (η*u) + (1+Real.log u)*(1/u)))

lemma price_eq (he : 0 < η) (hu : 0 < u) (K C : ℝ) :
    Real.sqrt η*(K*η/(η*u)^(3/2:ℝ)) +
      4*(Real.sqrt η*(C/Real.sqrt (η*u)*(cube (η*u)+logPrice η (η*u)))) =
      oddPrice K C η u := by
  rw [oddPrice,Real.mul_rpow he.le hu.le,Real.sqrt_mul he.le,logPrice,
    mul_div_cancel_left₀ _ he.ne',show η/(η*u) = 1/u by field_simp,
    show η^(3/2:ℝ) = η*Real.sqrt η by
      rw [Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add he,Real.rpow_one]]
  have := Real.sqrt_pos.mpr he
  have := Real.sqrt_pos.mpr hu
  have := Real.rpow_pos_of_pos hu (3/2)
  field_simp

lemma depth_pos (a : Data) (hz : 0 < z.re) : 0 < depth a z :=
  norm_pos_iff.mpr (div_ne_zero (right_ne hz) Data.Valid.Λ_ne)

lemma Reading.odd_est (h : Reading a b o z K C) (hz : 0 < z.re) (i : Channel) :
    Estimate 1 (fun n => piece a o z true i n - nominal a o.χ z i n)
      (oddPrice K C o.η (depth a z) / unit a true i) := by
  obtain ⟨P,hP,hh⟩ := h.odd
  have hv := residual h.ok.1 h.radius hP i
  let r := dist₀ a o z
  have h₁ : Estimate 1 (fun n => model0 o.η P i n - diag0 a o z i n)
      (4*(Real.sqrt o.η*(C/Real.sqrt r*(cube r+logPrice o.η r)))) := by
    apply pair_est
    · intro n hn; simp [model0,diag0,hn]
    intro n hn
    rw [model0,diag0,ite_eq_left hn,ite_eq_left hn,← mul_sub,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hh _ _) (Real.sqrt_nonneg _)
  have h₂ := normalized h.ok (hv.add h₁ zero_le_one) true i
  unfold r dist₀ at h₂
  erw [price_eq h.ok.1 (depth_pos a hz)] at h₂
  apply h₂.mono
  intro n
  simp only [piece_eq,← diag_eq h.ok hz,Pi.add_apply,sub_add_sub_cancel,sub_div,physical]
  exact le_rfl

end Emission
end DelayedHopf
