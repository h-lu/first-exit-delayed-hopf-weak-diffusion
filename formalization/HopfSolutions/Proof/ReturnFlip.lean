module

public import HopfSolutions.Proof.ReturnWeighted

/-! Reversal of a scalar characteristic and its angular clock. -/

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

open Radial

variable {Z f : ℝ → ℂ}

lemma reverse_mem (hs : s ∈ Icc (-y) (-x)) : -s ∈ Icc x y :=
  ⟨by linarith [hs.2],by linarith [hs.1]⟩

lemma reverse_D (hs : HasDerivWithinAt f z (Icc x y) (-s)) :
    HasDerivWithinAt (fun u => f (-u)) (-z) (Icc (-y) (-x)) s := by
  simpa only [Function.comp_def,neg_smul,one_smul] using
    hs.scomp s (hasDerivAt_id' s).neg.hasDerivWithinAt (fun _ hu => reverse_mem hu)

def reflected (Z : ℝ → ℂ) (s : ℝ) := conj (Z (-s))

lemma reflected_D (hs : HasDerivAt Z (-c) (-s)) :
    HasDerivAt (reflected Z) (-(-conj c)) s := by
  have ht : HasDerivAt (fun u => Z (-u)) c s := by
    simpa only [Function.comp_def,neg_smul,one_smul,neg_neg] using
      hs.scomp s (hasDerivAt_id' s).neg
  rw [neg_neg]
  exact ht.star

lemma reverse_turn (c z : ℂ) : turn (-conj c) (conj z) = turn c z := by
  rw [turn,turn,neg_div,← map_div₀,Complex.neg_im,Complex.conj_im,neg_neg]

lemma reverse_real (χ : ℝ) (c z : ℂ) :
    (-conj c*principal (-χ) (conj z)).re = -(c*principal χ z).re := by
  have he : principal (-χ) (conj z) = conj (principal χ z) := by
    simp [ZeroMode.principal,beta,map_ofNat]
  rw [he,neg_mul,← map_mul,Complex.neg_re,Complex.conj_re]

structure Flow (η χ χ₀ K M : ℝ) (c : ℂ) (Z f : ℝ → ℂ) (I : Set ℝ) : Prop where
  lower : 1 ≤ ‖c‖
  cap : ‖c‖ ≤ 2
  rate : 0 ≤ K
  fee : 0 ≤ M
  phase : |χ| ≤ χ₀
  deriv : ∀ s ∈ I, HasDerivAt Z (-c) s
  slit : ∀ s ∈ I, Z s ∈ Complex.slitPlane
  range : ∀ s ∈ I, Range η ‖Z s‖
  sign : ∀ s ∈ I, 0 ≤ turn c (Z s)
  steps : ∀ s ∈ I, ∃ u e : ℂ, HasDerivWithinAt f (u * f s+e) I s ∧
    u.re = (c*principal χ (Z s)).re ∧
    ‖e‖ ≤ K*(sumWeight η ‖Z s‖/‖Z s‖)*‖f s‖ + M*η/‖Z s‖^2

end ReturnMap
end DelayedHopf
