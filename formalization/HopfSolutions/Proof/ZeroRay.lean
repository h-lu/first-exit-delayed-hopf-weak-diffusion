module

public import HopfSolutions.Proof.ZeroEstimate

/-! Geometry of the direct line and its incoming derivative sign. -/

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

abbrev ray (a : Data) := velocity a .direct 0

lemma backward_upper (ha : a.Valid) (hx : F.center = some x)
    (hy : a.Y-ρ ≤ z.im) (hs : s ∈ Icc (x-ρ) z.re) :
    upper a F ρ (along z (ray a) s) := by
  refine ⟨x,hx,?_,?_⟩
  · rw [(velocity_slope ha .direct 0).re]
    exact hs.1
  rw [along_im,show (ray a).im = -a.p by simp [ray,velocity,Channel.coeff]]
  exact hy.trans (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr hs.2) (neg_nonpos.mpr ha.p_pos.le)))

lemma lower_left (hs : Shape a b η B F) (hr : Atlas.Size a b.h₀ ρ) (hx : F.center = some x) :
    F.left ≤ x-ρ := by
  rw [hs.center _ hx]
  linarith [hs.lower,(lt_min_iff.mp hr.small).1,hr.pos]

lemma vertical (a : Data) (η χ : ℝ) (X : Space) (z : ℂ) (s : ℝ) :
    a.Λ * shiftedGap a η χ X (along z (ray a) s) =
      a.Λ * shiftedGap a η χ X z + Complex.I*((1+(a.p:ℂ)^2)*(s-z.re)) := by
  simp only [Data.Λ,shiftedGap,along,ray,velocity,ite_true,Channel.coeff,id_eq]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma incoming_dist (he : 0 < η) (hi : (a.Λ*shiftedGap a η χ X z/η).im ≤ 0)
    (hs : s ≤ z.re) :
    ‖shiftedGap a η χ X z‖ ≤ ‖shiftedGap a η χ X (along z (ray a) s)‖ := by
  have hp : 0 < ‖a.Λ‖ := norm_pos_iff.mpr Data.Valid.Λ_ne
  have hh : (a.Λ*shiftedGap a η χ X z).im ≤ 0 := by
    rw [Complex.div_ofReal_im] at hi
    simpa using (div_le_iff₀ he).mp hi
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← norm_mul,← norm_mul,vertical]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.I_mul_re,Complex.I_mul_im,← Complex.ofReal_pow,← Complex.ofReal_one,
    ← Complex.ofReal_add,← Complex.ofReal_sub,← Complex.ofReal_mul,Complex.ofReal_re,
    Complex.ofReal_im,neg_zero,add_zero]
  have hd : (1+a.p^2)*(s-z.re) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hs)
  nlinarith only [mul_nonneg_of_nonpos_of_nonpos hh hd,sq_nonneg ((1+a.p^2)*(s-z.re))]

end ZeroMode
end DelayedHopf
