module

public import HopfSolutions.Proof.ZeroNorm

/-! Linear growth bound at a larger component away from the tip disks. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ZeroMode

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

open Estimates

def awayRate (a : Data) (b : Setup) (ρ C K L H : ℝ) :=
  2*(diagonalCost L*amp ρ^2 + 2*L^3*amp ρ^2*(1+correctionCost a L*amp ρ^2)) +
    |forcingCost a b ρ C K L H| *amp ρ^4

lemma away_nn (a : Data) (b : Setup) (ρ C K H : ℝ) (hl : 0 < L) :
    0 ≤ awayRate a b ρ C K L H := by
  have := correction_nn a L
  unfold awayRate diagonalCost
  positivity

lemma amp_le (hρ : 0 < ρ) (hr : ρ ≤ r) : amp r ≤ amp ρ :=
  by
    simpa only [one_div,amp] using one_div_le_one_div_of_le
      (Real.sqrt_pos.mpr hρ) (Real.sqrt_le_sqrt hr)

def changeCost (a : Data) (ρ L : ℝ) := correctionCost a L*amp ρ^2

lemma change_nn (a : Data) (ρ L : ℝ) : 0 ≤ changeCost a ρ L :=
  mul_nonneg (correction_nn a L) (sq_nonneg _)

lemma change_le (a : Data) (L : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ r) (he : 0 < η) (hg : η ≤ M) :
    correctionCost a L*η*amp r^2 ≤ changeCost a ρ L*M := by
  have ha := amp_pos (hρ.trans_le hr)
  have hl := correction_nn a L
  have hx := amp_le hρ hr
  rw [changeCost,mul_right_comm]
  gcongr

namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (q : Prepared h)
include q


lemma away_load (ht : t ∈ h.region) (hr : ρ ≤ F.dist a t)
    (he : η ≤ size h .outer i t) (hg : size h .outer i.other t ≤ size h .outer i t) :
    Estimates.measure h t (loading h .outer i t 0) ≤
      awayRate a b ρ C K L H * size h .outer i t := by
  have hp : Atlas.Region a F ρ t .outer := hr
  have hs := h.stage ht hp
  have hh := hs.range.ap
  have hv := amp_le h.level.pos hr
  have hl := h.level.Lpos
  have hd : Estimates.measure h t (rest h .outer i t 0) ≤
      diagonalCost L*amp ρ^2*size h .outer i t := by
    rw [rest,zero_smul,sub_zero]
    apply (diagonal_le hs.base hs.range hs.radius.le h.beta_bound hs.slope le_rfl i).trans
    have := size_nn h ht .outer i
    change diagonalCost L * _ * size h .outer i t ≤ _
    unfold diagonalCost
    gcongr
  have hx := h.ep
  have hk := h.ep.trans_le he
  have hy : Estimates.error h i.other t ≤ (1+changeCost a ρ L)*size h .outer i t := by
    rw [add_mul,one_mul]
    exact (q.raw ht hp i.other).trans
      (add_le_add hg (change_le a L h.level.pos hr h.ep he))
  have hc : 2*L^3*amp (F.dist a t)^2*Estimates.error h i.other t ≤
      2*L^3*amp ρ^2*((1+changeCost a ρ L)*size h .outer i t) :=
    mul_le_mul (by gcongr) hy (error_nn h ht _) (by positivity)
  have hf : forcingCost a b ρ C K L H*η*amp (F.dist a t)^4 ≤
      |forcingCost a b ρ C K L H| *size h .outer i t*amp ρ^4 := by
    have := le_abs_self (forcingCost a b ρ C K L H)
    gcongr
  apply (q.load_size ht hp i 0).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hd hc) (by norm_num : (0:ℝ) ≤ 2)) hf).trans_eq
  unfold awayRate changeCost; ring
end Prepared

end ZeroMode
end DelayedHopf
