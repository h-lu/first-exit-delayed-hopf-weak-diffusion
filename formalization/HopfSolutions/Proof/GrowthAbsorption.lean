module

public import HopfSolutions.Proof.GrowthCost

/-! Loss absorption with the heat margin kept explicit. Frequencies zero and one require no heat margin. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Growth

open Tracks Passage Spectral

variable {x y t s r a' b' c A B C D L M : ℝ} {I : Set ℝ} {f g ρ : ℝ → ℝ}
variable {u : ℝ → ℂ} {z v w : ℂ} {m k d : ℕ} {i : Channel} {n : ℤ}
variable {P Q H : ℕ → ℂ} {U V : ℝ → ℕ → ℂ} {u₀ v₀ w₀ : Jet}
variable {a : Data} {b : Setup} {η χ χ₀ : ℝ} {X : Space} {F : Frame}

namespace Room
variable (h : Room a b η)
include h

lemma radius_pos (F : Frame) (hx : x ≤ F.right) : 0 < F.rad b η x :=
  h.lower (rad_lower F h.Rpos h.ep h.spare hx)

lemma first_room : unitCost a * (b.Cstar+2) ≤ b.Rstar :=
  ((le_max_left ..).trans (le_max_right ..)).trans h.large

lemma heat_room : 8*unitCost a*(b.Cstar+1) ≤ b.Rstar*a.p :=
  (div_le_iff₀ h.valid.p_pos).mp (((le_max_right ..).trans (le_max_right ..)).trans h.large)

lemma excess (hR : b.Rstar*η ≤ r) (hd : A ≤ -(b.Rstar*η)) (i n) :
    A + loss (bigDegree b η) r (dx a η i n) (dxx a η i n) ≤
      unitCost a * η * (|(n:ℝ)|-1) := by
  unfold loss
  linarith only [hd,dx_bound h.valid h.ep h.pos h.normal i n,h.second hR i n,
    mul_le_mul_of_nonneg_right h.first_room h.ep.le]

lemma low_absorb (hR : b.Rstar*η ≤ r) (hd : A ≤ -(b.Rstar*η)) (i : Channel) (hn : |n| ≤ 1) :
    A + loss (bigDegree b η) r (dx a η i n) (dxx a η i n) ≤ 0 :=
  (h.excess hR hd i n).trans (mul_nonpos_of_nonneg_of_nonpos
    (mul_pos (unit_pos h.valid) h.ep).le (sub_nonpos.mpr (by exact_mod_cast hn)))

lemma absorb_all (hR : b.Rstar*η ≤ r) (hd : A ≤ -(b.Rstar*η)) (i n P) :
    (A + loss (bigDegree b η) r (dx a η i n) (dxx a η i n)) / r *
      moment (bigDegree b η) r P ≤
    (a.p/8*(n:ℝ)^2/η) * pnorm (bigDegree b η) r P := by
  have hu := unit_pos h.valid
  have he := h.ep
  have hr := h.lower hR
  have hp := h.valid.p_pos
  have ht := h.excess hR hd i n
  have hx : |(n:ℝ)|-1 ≤ (n:ℝ)^2 := by nlinarith [sq_nonneg (|(n:ℝ)|-1),sq_abs (n:ℝ)]
  apply (mul_le_mul (div_le_div_of_nonneg_right
    (ht.trans (mul_le_mul_of_nonneg_left hx (by positivity))) hr.le)
    (moment_le hr.le _ P) (moment_nn hr.le _ _) (by positivity)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pnorm_nn hr.le _ _)
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hr he]
  have h₁ := mul_le_mul_of_nonneg_left (degree_upper h.Cgt he h.small.2)
    (show 0 ≤ unitCost a*η*(n:ℝ)^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h.heat_room (show 0 ≤ η*(n:ℝ)^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hR (show 0 ≤ a.p*(n:ℝ)^2 by positivity)
  linarith only [h₁,h₂,h₃]

lemma heat (χ : ℝ) (X : Space) (m : ℕ) (i : Channel) (n : ℤ) :
    1 + (3*a.p/4)*(n:ℝ)^2/η ≤ ((params a η χ X m).heat i n).re := by
  rw [heat_re]
  have hu := h.normal.2
  rw [omega,eps] at hu
  apply add_le_add le_rfl
  rw [div_le_iff₀ h.ep]
  linarith only [mul_le_mul_of_nonneg_left (show 3/4 ≤ a.D*η^4*(N a η:ℝ)^2 by linarith only [hu])
    (mul_nonneg h.valid.p_pos.le (sq_nonneg (n:ℝ)))]
end Room

end Growth
end DelayedHopf
