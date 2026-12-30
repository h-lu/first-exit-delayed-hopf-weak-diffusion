module

public import HopfSolutions.Proof.SendPass

/-! Conversion from the pole distance to the Euclidean radius of the enlarged coordinate. -/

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

lemma norm_one_le (a : Data) : 1 ≤ ‖a.Λ‖ := by
  simpa [Data.Λ] using Complex.abs_im_le_norm a.Λ

lemma depth_norm (a : Data) (z : ℂ) : depth a z * ‖a.Λ‖ = ‖z‖ := by
  rw [depth,norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr Data.Valid.Λ_ne)]

lemma depth_le (a : Data) (z : ℂ) : depth a z ≤ ‖z‖ :=
  (le_mul_of_one_le_right (norm_nonneg _) (norm_one_le a)).trans_eq (depth_norm a z)

lemma depth_ge (h : Reading a b o z K C) : 1 ≤ depth a z :=
  le_of_mul_le_mul_left ((mul_one o.η).le.trans h.scale) h.ok.1

lemma change_cost (hu : 0 < depth a z) (K s : ℝ) :
    K/(depth a z)^s = K*‖a.Λ‖^s/‖z‖^s := by
  have hl := zero_lt_one.trans_le (norm_one_le a)
  have h₁ := Real.rpow_pos_of_pos hl s
  rw [← depth_norm a z,Real.mul_rpow hu.le hl.le,mul_div_mul_right _ _ h₁.ne']

lemma change_cost₁ (a : Data) (z : ℂ) (K : ℝ) :
    K/depth a z = K*‖a.Λ‖/‖z‖ := by
  rw [← depth_norm a z,mul_div_mul_right _ _ (norm_ne_zero_iff.mpr Data.Valid.Λ_ne)]

lemma oddPrice_le (hk : 0 < K) (hc : 0 < C) (hu : 1 ≤ u) :
    oddPrice K C 0 u ≤ (K+4*C)*(1+Real.log u)/u^(3/2:ℝ) := by
  have hp := zero_lt_one.trans_le hu
  have hh := Real.sqrt_pos.mpr hp
  have hh' : u^(3/2:ℝ) = u*Real.sqrt u := by
    rw [Real.sqrt_eq_rpow,show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hp,Real.rpow_one]
  have hz : Hyperbolic.cube 0 = 0 := Real.zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0)
  rw [oddPrice,zero_mul,hz,zero_add,hh']
  field_simp
  nlinarith [Real.log_nonneg hu]

def oddK (a : Data) (K C : ℝ) (i : Channel) :=
  (K+4*C)*‖a.Λ‖^(3/2:ℝ)/unit a true i
def evenK (a : Data) (K : ℝ) (i : Channel) := K*‖a.Λ‖/unit a false i
def zeroK (a : Data) (K : ℝ) := K*‖a.Λ‖^(2/3:ℝ)/unit a false .direct

lemma odd_scale (hk : 0 < K) (hc : 0 < C) (hu : 1 ≤ depth a z) (i : Channel)
    (hb : oddK a K C i ≤ D) :
    oddPrice K C 0 (depth a z)/unit a true i ≤ D*(1+Real.log ‖z‖)/‖z‖^(3/2:ℝ) := by
  have hl := zero_lt_one.trans_le hu
  have hm := Real.log_le_log hl (depth_le a z)
  apply (div_le_div_of_nonneg_right (oddPrice_le hk hc hu) (unit_pos ..).le).trans
  rw [change_cost hl,show (K+4*C)*(1+Real.log (depth a z))*‖a.Λ‖^(3/2:ℝ)/
      ‖z‖^(3/2:ℝ)/unit a true i = oddK a K C i * (1+Real.log (depth a z))/‖z‖^(3/2:ℝ) by
        unfold oddK; ring]
  have := unit_pos a true i
  have hd : 0 ≤ D := le_trans (by unfold oddK; positivity) hb
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul hb (by linarith) (by linarith [Real.log_nonneg hu]) hd

end Emission
end DelayedHopf
