module

public import HopfSolutions.Proof.ZeroMiddle

/-! Uniform zero-mode estimates on the slab and the two extra bounds on the upper disk. -/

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

open Estimates Scalar

def middleCost (a : Data) (b : Setup) (χ₀ ρ C K L H : ℝ) :=
  throughCost a b ρ C K L H (middleEntry a b χ₀ ρ C K L H)

def zeroCost (a : Data) (b : Setup) (χ₀ ρ C K L H : ℝ) :=
  middleCost a b χ₀ ρ C K L H + upperCost a b χ₀ ρ C K L H

lemma disk_upper (hp : F.patch a ρ t = .upper) : upper a F ρ t := by
  unfold Frame.patch at hp
  cases hx : F.center with
  | none => simp [hx] at hp
  | some x =>
    simp only [hx] at hp
    have hu : ‖gapUp a x t‖ ≤ ρ := by
      split at hp
      · assumption
      split at hp <;> contradiction
    refine ⟨x,hx,?_,?_⟩
    · have hh := (Complex.re_le_norm _).trans hu
      rw [upper_re] at hh
      linarith
    have hh := (Complex.im_le_norm _).trans hu
    rw [upper_im] at hh
    linarith

namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (q : Prepared h)
include q


omit q in
lemma fees (h : Scene a b η χ χ₀ ρ κ C K L H F) :
    0 < middleCost a b χ₀ ρ C K L H ∧ 0 < upperCost a b χ₀ ρ C K L H :=
  ⟨through_pos a b ρ C K L H (add_pos (middle_fees h).1 (middle_fees h).2).le,
    upper_pos h.valid b χ₀ ρ C H h.level.Kpos.le h.level.Lpos⟩

omit q in
lemma zero_pos (h : Scene a b η χ χ₀ ρ κ C K L H F) :
    0 < zeroCost a b χ₀ ρ C K L H := add_pos (fees h).1 (fees h).2

theorem global (hz : z ∈ h.region) (i : Channel) :
    Estimates.error h i z ≤ zeroCost a b χ₀ ρ C K L H * power (η/F.dist a z) := by
  have hr := h.range hz.1
  rcases sides a F ρ z with hm|hu
  · have he := (add_pos (middle_fees h).1 (middle_fees h).2).le
    have ht : Estimates.error h i z ≤ middleCost a b χ₀ ρ C K L H * power η :=
      q.through (compact_center h) (fun _ hv => hv.1) (fun _ hv => far h.size hv.2) he
        (power_unit h.ep hr.eta) (fun _ hv j => q.middle_contact hv j) ⟨hz,hm⟩ i
    exact ht.trans (mul_le_mul (le_add_of_nonneg_right (fees h).2.le)
      (power_less hr) (power_pos h.ep).le (zero_pos h).le)
  exact (q.tips hz hu i).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (fees h).1.le) (power_pos (div_pos h.ep hr.rp)).le)

lemma special (hz : z ∈ h.region) (hp : F.patch a ρ z = .upper) :
    Estimates.error h .reflected z ≤ zeroCost a b χ₀ ρ C K L H * η/F.dist a z ∧
      ((a.Λ*shiftedGap a η χ h.X z/η).im ≤ 0 →
        Estimates.error h .direct z ≤
          zeroCost a b χ₀ ρ C K L H * η*(1+Real.log (F.dist a z/η))/F.dist a z) := by
  have hu := disk_upper hp
  have hr := h.range hz.1
  have hh : upperCost a b χ₀ ρ C K L H ≤ zeroCost a b χ₀ ρ C K L H :=
    le_add_of_nonneg_left (fees h).1.le
  constructor
  · have hf := (le_add_of_nonneg_left (add_nonneg
      (line_nn h.valid b χ₀ ρ C H h.level.Kpos.le h.level.Lpos) (correction_nn a L))).trans hh
    exact (q.opposite hz hu).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf h.ep.le) hr.rp.le)
  intro hi
  have ht := Real.log_nonneg ((one_le_div h.ep).mpr hr.small)
  exact (q.incoming_bound hz hu hi).trans (div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hh h.ep.le).trans
      (le_mul_of_one_le_right (mul_pos (zero_pos h) h.ep).le (le_add_of_nonneg_right ht))) hr.rp.le)
end Prepared

end ZeroMode
end DelayedHopf
