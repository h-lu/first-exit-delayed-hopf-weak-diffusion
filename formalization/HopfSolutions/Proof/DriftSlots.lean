module

public import HopfSolutions.Proof.DriftScalar

/-! First variations of the triple convolution, uniformly over the three time slots. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Drift

open Bromwich
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x y v t s r α ν B C D L K : ℝ} {w b c z : ℂ} {n : ℤ}
variable {P Q R S : Spectrum} {f g : ℝ → ℂ} {F G : ℝ → E}

open Arc

def Window (P : Spectrum) (B x : ℝ) := ∀ t ∈ Icc (0:ℝ) x, ‖P t - e‖ ≤ B*baseRate x

lemma windows (h : Weak w P Q) : ∃ B ≥ (0:ℝ), ∀ᶠ x in 𝓝[>] (0:ℝ), Window P B x := by
  obtain ⟨B,hB,hp⟩ := h.near
  exact ⟨B,hB.le,uniform (F := fun x => P x-e) (d := baseRate)
    (fun _ hu _ _ hh => Real.rpow_le_rpow hu hh (by norm_num))
    (Real.zero_rpow (by norm_num)) hp hB.le (by rw [h.zero,sub_self])⟩

lemma Window.mono (h : Window P B x) (hx : 0 ≤ x) (hl : B ≤ L) : Window P L x :=
  fun _ ht => (h _ ht).trans (mul_le_mul_of_nonneg_right hl (rate_nn hx))

lemma four_windows (hp : Weak w P Q) (hq : Weak b Q P) (hr : Weak w R S) (hs : Weak b S R) :
    ∃ B ≥ (0:ℝ), ∀ᶠ x in 𝓝[>] (0:ℝ),
      Window P B x ∧ Window Q B x ∧ Window R B x ∧ Window S B x := by
  obtain ⟨a,ha,h₁⟩ := windows hp
  obtain ⟨b,hb,h₂⟩ := windows hq
  obtain ⟨c,hc,h₃⟩ := windows hr
  obtain ⟨d,hd,h₄⟩ := windows hs
  refine ⟨a+b+c+d,by positivity,?_⟩
  filter_upwards [small,h₁,h₂,h₃,h₄] with x hx hP hQ hR hS
  exact ⟨hP.mono hx.1.le (by linarith),hQ.mono hx.1.le (by linarith),
    hR.mono hx.1.le (by linarith),hS.mono hx.1.le (by linarith)⟩

variable {a d u v : Modes}

lemma next_to_e (ha : ‖a-e‖ ≤ B*baseRate x) (hB : 0 ≤ B) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖a‖ ≤ B+2 := by
  have hh := norm_sub_norm_le a e
  rw [e_norm] at hh
  linarith only [hh,ha,mul_le_of_le_one_right hB (rate_le hx)]

lemma diff_near (hu : ‖u-e‖ ≤ B*baseRate x) (hv : ‖v-e‖ ≤ B*baseRate x) :
    ‖u-v‖ ≤ 2*B*baseRate x := by
  have h := norm_sub_le_norm_sub_add_norm_sub u e v
  rw [norm_sub_rev e v] at h
  linarith

lemma one_slot (ha : ‖a-e‖ ≤ B*baseRate x) (hd : ‖d-e‖ ≤ B*baseRate x)
    (hu : ‖u-e‖ ≤ B*baseRate x) (hv : ‖v-e‖ ≤ B*baseRate x)
    (hB : 0 ≤ B) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖mul (mul a d) (u-v)‖ ≤ (B+2)^2*(2*B)*baseRate x := by
  have ht := (mul_norm ..).trans (mul_le_mul (next_to_e ha hB hx)
    (next_to_e hd hB hx) (norm_nonneg _) (by positivity))
  exact (mul_norm ..).trans ((mul_le_mul ht (diff_near hu hv) (norm_nonneg _)
    (by positivity)).trans_eq (by ring))

lemma slot_error (ha : ‖a-e‖ ≤ B*baseRate x) (hd : ‖d-e‖ ≤ B*baseRate x)
    (hu : ‖u-e‖ ≤ B*baseRate x) (hv : ‖v-e‖ ≤ B*baseRate x)
    (hB : 0 ≤ B) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖mul (mul a d) (u-v) - mul (mul e e) (u-v)‖ ≤ (B+4)*B*(2*B)*pow7 x := by
  have h₁ : mul a d - mul e e = mul d (a-e) + mul e (d-e) := by
    rw [map_sub,map_sub,mul_comm' d a,mul_comm' d e]
    abel
  have ht : ‖mul a d - mul e e‖ ≤ (B+4)*B*baseRate x := by
    rw [h₁]
    refine (norm_add_le_of_le ((mul_norm ..).trans (mul_le_mul (next_to_e hd hB hx)
      ha (norm_nonneg _) (by positivity))) ((mul_norm ..).trans
        (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))).trans_eq ?_
    rw [e_norm]
    ring
  rw [mul_comm' (mul a d),mul_comm' (mul e e),← map_sub,mul_comm']
  have h₀ := rate_nn hx.1
  refine (mul_norm ..).trans ((mul_le_mul ht (diff_near hu hv) (norm_nonneg _)
    (by positivity)).trans_eq ?_)
  rw [← rate_sq hx.1]
  ring

end Drift
end DelayedHopf
