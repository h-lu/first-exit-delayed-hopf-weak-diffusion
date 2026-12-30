module

public import HopfSolutions.Proof.FastSource

/-! The rounded spatial degree and the unrounded terminal clock have the required joint scaling. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Fast

open Tracks Passage Spectral
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s t T A M D : ℝ}
variable {z c : ℂ} {I : Set ℝ} {i : Channel} {X : Space} {m d : ℕ} {n : ℤ}
variable {J P Q : Jet} {U V W : ℝ → Jet} {p q : ℤ → ℝ}
variable {F : System}

lemma terminal_nn (η) : 0 ≤ terminal η := sq_nonneg _

lemma quarter_zero : Tendsto (fun η : ℝ => η^(1/4:ℝ)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0)] using
    (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/4)).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto

lemma quarter_time :
    Tendsto (fun η : ℝ => η^(1/4:ℝ)*(terminal η+1)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [terminal,L_eq,neg_sq,add_comm (1:ℝ),sq_abs] using Arc.pow7_limit

lemma quarter_sq (he : 0 < η) : η^(1/4:ℝ)*η^(1/4:ℝ) = √η := by
  rw [← Real.rpow_add he,Real.sqrt_eq_rpow]
  norm_num

lemma width_eq (he : 0 < η) : width η = η*η^(1/4:ℝ) := by
  change η^(5/4:ℝ) = _
  rw [show (5/4:ℝ) = 1/4+1 by norm_num,Real.rpow_add_one he.ne',mul_comm]

lemma width_zero : Tendsto width (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := eta_tendsto.mul quarter_zero
  rw [zero_mul] at h
  exact h.congr' (Eventually.mono self_mem_nhdsWithin (fun η he => (width_eq he).symm))

lemma sqrt_zero : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa using eta_tendsto.sqrt

lemma sqrt_time :
    Tendsto (fun η => √η*(terminal η+1)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := quarter_zero.mul quarter_time
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eta_small] with η he
  rw [← mul_assoc,quarter_sq he.1]

lemma eta_time :
    Tendsto (fun η => η*(terminal η+1)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := sqrt_zero.mul sqrt_time
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eta_small] with η he
  rw [← mul_assoc,Real.mul_self_sqrt he.1.le]

lemma charge_sqrt (K) :
    Tendsto (fun η => charge K (terminal η)*√η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (sqrt_time.const_mul (3+2*K)).sub sqrt_zero
  rw [mul_zero,sub_zero] at h
  exact h.congr fun η => by unfold charge forward; ring

lemma rounded (η : ℝ) : (smallDegree η:ℝ) ≤ terminal η+1 :=
  (Nat.ceil_lt_add_one (terminal_nn η)).le

lemma degree_eventually (hb : 1 ≤ b.Cstar) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), smallDegree η ≤ bigDegree b η := by
  filter_upwards [eta_small,eta_time.eventually (ge_mem_nhds zero_lt_one)] with η he ht
  have h₁ : (smallDegree η:ℝ) ≤ bigDegree b η := by
    apply le_of_mul_le_mul_right _ he.1
    exact (mul_le_mul_of_nonneg_right (rounded η) he.1.le).trans
      ((mul_comm _ _).le.trans (ht.trans (hb.trans (degree_lower b he.1))))
  exact_mod_cast h₁


def Mesh (η r : ℝ) := η^2*(smallDegree η:ℝ) ≤ r*√η

lemma mesh_eventually (hR : 0 < R) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Mesh η (R*width η) := by
  filter_upwards [eta_small,quarter_time.eventually (ge_mem_nhds hR)] with η he ht
  have hv : η^2 = width η * √η * η^(1/4:ℝ) := by
    rw [width_eq he.1,mul_assoc,mul_assoc,mul_left_comm _ (√η),quarter_sq he.1,
      Real.mul_self_sqrt he.1.le,sq]
  unfold Mesh
  apply (mul_le_mul_of_nonneg_left (rounded η) (sq_nonneg _)).trans
  rw [hv,mul_assoc (width η * √η)]
  exact (mul_le_mul_of_nonneg_left ht (mul_nonneg (width_pos he.1).le (Real.sqrt_nonneg _))).trans_eq
    (by ring)

lemma mesh_one : ∀ᶠ η in 𝓝[>] (0:ℝ), Mesh η (width η) := by
  simpa only [one_mul] using mesh_eventually zero_lt_one

lemma eta_sqrt (he : η ∈ Ioc 0 1) : η ≤ √η :=
  Real.le_sqrt_of_sq_le (by nlinarith [he.1,he.2])

lemma shrink_eventually (K C M B : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Shrinks (terminal η) K (C*√η) M (B*√η) := by
  have ht := (charge_sqrt K).mul ((sqrt_zero.const_mul (M*(3*B^2))).const_add C)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with η h
  unfold Shrinks
  exact le_trans (le_of_eq (by ring)) h

lemma force_eventually (K H : ℝ) (hB : 0 < B) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), charge K (terminal η)*(η^2*H) ≤ B*√η/4 := by
  have ht := ((charge_sqrt K).mul eta_tendsto).mul_const H
  rw [zero_mul,zero_mul] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (by positivity : 0 < B/4)),eta_small] with η h he
  have hh := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg η)
  rw [show charge K (terminal η)*(η^2*H) =
      charge K (terminal η)*√η*η*H*√η by
    rw [mul_right_comm _ H,mul_right_comm _ η,mul_assoc (charge K (terminal η)),
      Real.mul_self_sqrt he.1.le]
    ring]
  exact hh.trans_eq (by ring)

end Fast
end DelayedHopf
