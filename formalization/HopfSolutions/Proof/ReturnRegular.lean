module

public import HopfSolutions.Proof.ReturnPatch

/-! A scalar comparison allowing the derivative of a small signed energy in the forcing. -/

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

structure Regular (η K M N : ℝ) (f : ℝ → ℂ) (g : ℝ → ℝ) (I : Set ℝ) : Prop where
  ep : 0 < η
  slope : 0 ≤ K
  fee : 0 ≤ M
  size : 0 ≤ N
  small : ∀ s ∈ I, |g s| ≤ N*η
  steps : ∀ s ∈ I, ∃ (u e : ℂ) (d : ℝ), HasDerivWithinAt f (u*f s+e) I s ∧
    HasDerivWithinAt g d I s ∧ u.re = 0 ∧ ‖e‖ ≤ K*‖f s‖ + M*η + d

def shield (η N : ℝ) (f : ℝ → ℂ) (g : ℝ → ℝ) (s : ℝ) :=
  ‖f s‖ - g s + (N+1)*η

lemma Regular.bounds (h : Regular η K M N f g I) (hs : s ∈ I) :
    ‖f s‖ + η ≤ shield η N f g s ∧ shield η N f g s ≤ ‖f s‖ + (2*N+1)*η := by
  obtain ⟨hh,ht⟩ := abs_le.mp (h.small s hs)
  unfold shield
  constructor <;> linarith

lemma Regular.estimate (h : Regular η K M N f g (Icc x y)) (hx : x ≤ y) (hw : y-x ≤ w) :
    ‖f y‖ ≤ (‖f x‖+(2*N+1)*η)*Real.exp ((K+M)*w) := by
  have he := h.ep
  have hn := h.size
  have hl := h.slope
  have hm := h.fee
  have hc : ContinuousOn (shield η N f g) (Icc x y) := by
    intro s hs
    obtain ⟨u,e,d,hd,ht,_⟩ := h.steps s hs
    exact (hd.continuousWithinAt.norm.sub ht.continuousWithinAt).add continuousWithinAt_const
  have ht := Radial.integrate (g := fun s => (K+M)*s) hx hc
  have hD : ∀ s ∈ Icc x y, Support (shield η N f g) (Icc x y) s
      ((K+M)*shield η N f g s) := by
    intro s hs
    obtain ⟨u,e,d,hd,hg,hu,hb⟩ := h.steps s hs
    have hh := (h.bounds hs).1
    apply (((modulus hd).minus hg).add (Support.of_deriv
      (hasDerivWithinAt_const _ _ ((N+1)*η)))).le
    rw [hu,zero_mul]
    nlinarith only [hb, mul_le_mul_of_nonneg_left hh (add_nonneg hl hm),
      mul_nonneg hl he.le,mul_nonneg hm (norm_nonneg (f s))]
  have hu := ht (fun s hs => ⟨K+M,by simpa using
    ((hasDerivAt_id' s).const_mul (K+M)).hasDerivWithinAt, hD s hs⟩)
  have hp := (h.bounds (right_mem_Icc.mpr hx)).1
  apply ((le_add_of_nonneg_right he.le).trans hp).trans
  apply hu.trans
  rw [← mul_sub]
  exact mul_le_mul (h.bounds (left_mem_Icc.mpr hx)).2
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw (add_nonneg hl hm)))
    (Real.exp_pos _).le (by positivity)

end ReturnMap
end DelayedHopf
