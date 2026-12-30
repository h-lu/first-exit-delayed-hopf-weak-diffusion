module

public import HopfSolutions.Proof.ReturnRegular

/-! Absorbing the reflected component by a signed energy in both orientations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ReturnMap

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part
open ZeroMode ZeroMode.Estimates ZeroMode.Scalar

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}

variable {f : ℝ → ℂ} {g : ℝ → ℝ}

lemma Regular.flip (h : Regular η K M N f g (Icc x y)) :
    Regular η K M N (fun s => f (-s)) (fun s => -g (-s)) (Icc (-y) (-x)) := by
  refine ⟨h.ep,h.slope,h.fee,h.size,fun s hs => ?_,?_⟩
  · simpa only [abs_neg] using h.small _ (reverse_mem hs)
  intro s hs
  obtain ⟨u,e,d,hd,hg,hu,hb⟩ := h.steps _ (reverse_mem hs)
  refine ⟨-u,-e,d,?_,?_,by rw [Complex.neg_re,hu,neg_zero],by rwa [norm_neg]⟩
  · rw [neg_mul,← neg_add]
    exact reverse_D hd
  · have hq := (hg.comp s (hasDerivAt_id' s).neg.hasDerivWithinAt (fun _ ht => reverse_mem ht)).neg
    simp only [mul_neg,mul_one,neg_neg] at hq
    exact hq

def regularFactor (K M N w : ℝ) := (2*N+1+1)*Real.exp ((K+M)*w)

lemma Regular.link (h : Regular η K M N f g (Icc x y)) (hx : x ≤ y) (hw : y-x ≤ w) :
    Link (regularFactor K M N w) η ‖f x‖ ‖f y‖ := by
  have hn := h.size
  exact scaled_link (norm_nonneg _) (norm_nonneg _) h.ep.le (by positivity)
    (Real.exp_pos _).le (h.estimate hx hw)
    (by simpa using h.flip.estimate (neg_le_neg hx) (show -x - -y ≤ w by linarith))

def penalty (a : Data) (B D : ℝ) := (B+2*D)^2/a.p

lemma reflected_energy (ha : a.Valid) (he : 0 < η) (hu : c.re = 2*a.p/η)
    (hb : ‖t‖ ≤ D) (B : ℝ) :
    B*‖z‖ ≤ penalty a B D*η + 2*inner ℝ z (c*z+t) := by
  have hp := ha.p_pos
  have hh : inner ℝ z (c*z) = 2*a.p/η*‖z‖^2 := by
    rw [Complex.inner,mul_assoc,Complex.mul_conj,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,Complex.normSq_eq_norm_sq,hu]
  have hv := (abs_le.mp ((abs_real_inner_le_norm z t).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg z)))).1
  rw [inner_add_right,hh]
  have hs : (B+2*D)*‖z‖ ≤ penalty a B D*η + 2*(2*a.p/η*‖z‖^2) := by
    unfold penalty
    field_simp
    nlinarith only [sq_nonneg ((B+2*D)*η - (1/2:ℝ)*(a.p*‖z‖)),
      sq_nonneg (a.p*‖z‖)]
  linarith only [hv,hs]

end ReturnMap
end DelayedHopf
