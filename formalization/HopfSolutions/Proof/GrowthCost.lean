module

public import HopfSolutions.Proof.GrowthRadius
public import HopfSolutions.Proof.TriangleRoom

/-! Absorbing the two spatial derivative costs by radius decrease and the quadratic heat gap. -/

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

def unitCost (a : Data) := 2*(a.D+2)*‖a.Λ‖

lemma unit_pos (ha : a.Valid) : 0 < unitCost a := by
  have := ha.D_pos
  have := norm_pos_iff.mpr (show a.Λ ≠ 0 from Data.Valid.Λ_ne)
  unfold unitCost
  positivity

def dx (a : Data) (η : ℝ) (i : Channel) (n : ℤ) :=
  diffusion a η i * (2*Complex.I*((n:ℂ)*N a η))

def dxx (a : Data) (η : ℝ) (i : Channel) (n : ℤ) :=
  velocity a i n * diffusion a η i

lemma diffusion_norm (ha : a.Valid) (he : 0 < η) (i : Channel) :
    ‖diffusion a η i‖ = a.D*‖a.Λ‖*η^3 := by
  cases i <;> simp [diffusion,Channel.coeff,norm_pow,abs_of_pos ha.D_pos,abs_of_pos he]

lemma dx_bound (ha : a.Valid) (he : 0 < η) (hn : 0 < N a η) (hh : Late.normal a η)
    (i n) : ‖dx a η i n‖ ≤ unitCost a * η * |(n:ℝ)| := by
  have hd := ha.D_pos
  have hp : 0 < (N a η:ℝ) := by exact_mod_cast hn
  have ht := hh.1
  rw [omega,eps] at ht
  have hu : a.D * η^2 * (N a η:ℝ) ≤ a.D+2 := by
    linarith only [ht,hd,mul_nonneg hd.le (sq_nonneg (1-η^2*(N a η:ℝ)))]
  rw [dx,norm_mul,diffusion_norm ha he,norm_mul,norm_mul,norm_mul,Complex.norm_I,
    Complex.norm_intCast,Complex.norm_intCast,abs_of_pos hp,show ‖(2:ℂ)‖ = 2 by norm_num,unitCost]
  linarith only [mul_le_mul_of_nonneg_right hu
    (show 0 ≤ ‖a.Λ‖*η*|(n:ℝ)| by positivity)]

lemma dxx_bound (ha : a.Valid) (he : 0 < η) (i n) :
    ‖dxx a η i n‖ ≤ unitCost a*η^3 := by
  rw [dxx,norm_mul,diffusion_norm ha he]
  apply (mul_le_mul_of_nonneg_right ((velocity_slope ha i n).bound ha) (by
    have := ha.D_pos; positivity)).trans
  unfold unitCost
  linarith only [show 0 ≤ ‖a.Λ‖*η^3 by positivity]

def radiusFloor (a : Data) (C : ℝ) :=
  max 2 (max (unitCost a * (C+2)) (8*unitCost a*(C+1)/a.p))

lemma radiusFloor_gt (a : Data) (C : ℝ) : 1 < radiusFloor a C :=
  lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_left ..)

structure Room (a : Data) (b : Setup) (η : ℝ) : Prop where
  valid : a.Valid
  small : η ∈ Ioc 0 1
  pos : 0 < N a η
  normal : Late.normal a η
  Cgt : 1 < b.Cstar
  large : radiusFloor a b.Cstar ≤ b.Rstar
  spare : 0 ≤ b.κ

namespace Room
variable (h : Room a b η)
include h
lemma Rgt : 1 < b.Rstar := (radiusFloor_gt ..).trans_le h.large
lemma Rpos : 0 < b.Rstar := zero_lt_one.trans (Rgt h)
lemma ep : 0 < η := h.small.1
lemma lower (hR : b.Rstar*η ≤ r) : 0 < r := (mul_pos h.Rpos h.ep).trans_le hR

lemma second (hR : b.Rstar*η ≤ r) (i n) :
    ‖dxx a η i n‖ * (bigDegree b η:ℝ) / r ≤ unitCost a*η*(b.Cstar+1) := by
  have he := h.ep
  have hc := h.Cgt
  have hu := unit_pos h.valid
  rw [div_le_iff₀ (h.lower hR)]
  have hr : η ≤ r := (le_mul_of_one_le_left he.le h.Rgt.le).trans hR
  apply (mul_le_mul_of_nonneg_right (dxx_bound h.valid he i n) (by positivity :
    (0:ℝ) ≤ (bigDegree b η:ℝ))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (by positivity))
  linarith only [mul_le_mul_of_nonneg_left (degree_upper hc he h.small.2)
    (show 0 ≤ unitCost a*η^2 by positivity)]
end Room

end Growth
end DelayedHopf
