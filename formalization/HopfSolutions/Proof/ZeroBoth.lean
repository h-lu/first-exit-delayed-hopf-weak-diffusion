module

public import HopfSolutions.Proof.ZeroApply

/-! Return to the uncorrected norm and reflect the upper estimates at the real axis. -/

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

def upperCost (a : Data) (b : Setup) (χ₀ ρ C K L H : ℝ) :=
  lineCost a b χ₀ ρ C K L H + correctionCost a L + oppositeCost a L

lemma upper_pos (ha : a.Valid) (b : Setup) (χ₀ ρ C H : ℝ) (hk : 0 ≤ K) (hl : 0 < L) :
    0 < upperCost a b χ₀ ρ C K L H :=
  add_pos_of_nonneg_of_pos (add_nonneg (line_nn ha b χ₀ ρ C H hk hl) (correction_nn a L))
    (opposite_pos ha hl)

lemma mirror_error (h : Scene a b η χ χ₀ ρ κ C K L H F) (hz : z ∈ h.region) (i : Channel) :
    Estimates.error h i z = Estimates.error h i.other (conj z) := by
  have he := h.slice.solved.2.2 hz
  have ht (d) : Estimates.gap h i z d = conj (Estimates.gap h i.other (conj z) d) := by
    simp only [Estimates.gap,offset,Pi.sub_apply,bottom,forced,map_sub,map_neg,coeff_conj,
      map_div₀,map_pow,Complex.conj_ofReal]
    rw [he,reflect,rev,neg_zero]
  unfold Estimates.error Estimates.measure pnorm
  simp only [ht,Complex.conj_re,Complex.norm_conj]

namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (q : Prepared h)
include q


lemma direct_bound (hz : z ∈ h.region) (hu : upper a F ρ z) :
    Estimates.error h .direct z ≤
      upperCost a b χ₀ ρ C K L H * power (η/F.dist a z) := by
  have hr := h.range hz.1
  have ht := q.raw hz (in_upper h.shape h.size hz.1 hu) .direct
  obtain ⟨x,hx,hy,hz'⟩ := hu
  have hv : Flight h x z := ⟨hx,hz,hy,hz'⟩
  rw [amp_sq hr.rp,mul_assoc,← div_eq_mul_inv] at ht
  have hp := power_pos (div_pos h.ep hr.rp)
  rw [upperCost,add_mul,add_mul]
  exact (ht.trans (add_le_add (hv.direct q) (mul_le_mul_of_nonneg_left (power_ge hr)
    (correction_nn a L)))).trans (le_add_of_nonneg_right (mul_pos (opposite_pos h.valid
      h.level.Lpos) hp).le)

lemma incoming_bound (hz : z ∈ h.region) (hu : upper a F ρ z)
    (hi : (a.Λ*shiftedGap a η χ h.X z/η).im ≤ 0) :
    Estimates.error h .direct z ≤ upperCost a b χ₀ ρ C K L H * η/F.dist a z := by
  have hr := h.range hz.1
  have ht := q.raw hz (in_upper h.shape h.size hz.1 hu) .direct
  obtain ⟨x,hx,hy,hz'⟩ := hu
  have hv : Flight h x z := ⟨hx,hz,hy,hz'⟩
  rw [amp_sq hr.rp,← div_eq_mul_inv] at ht
  rw [upperCost,add_mul,add_div,add_mul,add_div]
  exact (ht.trans (add_le_add (hv.incoming q hi) le_rfl)).trans
    (le_add_of_nonneg_right (div_pos (mul_pos (opposite_pos h.valid h.level.Lpos) h.ep) hr.rp).le)

lemma upper_bound (hz : z ∈ h.region) (hu : upper a F ρ z) (i : Channel) :
    Estimates.error h i z ≤ upperCost a b χ₀ ρ C K L H * power (η/F.dist a z) := by
  cases i
  · exact q.direct_bound hz hu
  apply (q.opposite hz hu).trans
  rw [mul_div_assoc]
  have hn := line_nn h.valid b χ₀ ρ C H h.level.Kpos.le h.level.Lpos
  have hr := h.range hz.1
  exact mul_le_mul (le_add_of_nonneg_left (add_nonneg hn (correction_nn a L)))
    (power_ge hr) (div_pos h.ep hr.rp).le
    (upper_pos h.valid b χ₀ ρ C H h.level.Kpos.le h.level.Lpos).le

lemma tips (hz : z ∈ h.region) (hu : upper a F ρ z ∨ upper a F ρ (conj z)) (i : Channel) :
    Estimates.error h i z ≤ upperCost a b χ₀ ρ C K L H * power (η/F.dist a z) := by
  rcases hu with hu|hu
  · exact q.upper_bound hz hu _
  rw [mirror_error h hz,← dist_conj F a z]
  exact q.upper_bound (slab_mirror hz) hu _
end Prepared

end ZeroMode
end DelayedHopf
