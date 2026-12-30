module

public import HopfSolutions.Proof.ScaledSlaving

/-! Uniform local bounds used in the slaving and carrier equations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Scaled

open Passage Tracks Growth Spectral Carrier

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}


structure Stage (a : Data) (b : Setup) (η χ : ℝ) (t : ℂ) (κ w r K : ℝ)
    (P Q : Field.Packet) (J : Jet) : Prop extends Budget η r (bigDegree b η) w K J where
  room : Room a b η
  phase : ‖beta χ‖ ≤ K
  third : ‖DelayedHopf.third a χ‖ ≤ K
  scale : 0 < κ
  spare : 8*w ≤ κ*r
  cost : spatialFactor a κ ≤ K
  slope : Detuning a η K t
  main : Each (bigDegree b η) (κ*r/2) P (K*amp r)
  speed : Each (bigDegree b η) (κ*r/2) Q (K*amp r^3)
  high : Mass (bigDegree b η) w (tail true η J) (K*η*amp r^3)

def provisional (η r : ℝ) := fraction η r ^ 3 * amp r
def improved (η r : ℝ) := η * amp r^3

lemma Range.improve (h : Range η r) :
    improved η r = fraction η r * provisional η r := by
  unfold improved provisional
  rw [show η*amp r^3 = η*amp r^2*amp r by ring,h.ratio]; ring

lemma Range.relax (h : Range η r) : improved η r ≤ provisional η r := by
  rw [h.improve]
  exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg h.fp.le _) h.ap.le) h.f1

lemma Range.lower (h : Range η r) : η ≤ improved η r :=
  le_mul_of_one_le_right h.ep.le (one_le_pow₀ h.a1)

lemma Detuning.up (h : Detuning a η C t) (he : 0 ≤ η) (hk : C ≤ K) :
    Detuning a η K t :=
  ⟨h.size.trans hk,fun _ _ _ _ _ hn => (h.one _ _ _ _ _ hn).trans
    (mul_le_mul_of_nonneg_right hk he),fun _ _ _ _ _ hn => (h.three _ _ _ _ _ hn).trans hk⟩

lemma Budget.up (h : Budget η r m w C J) (hk : C ≤ K) : Budget η r m w K J :=
  ⟨h.range,h.radius,h.bound.trans hk,h.odd.mono (mul_le_mul_of_nonneg_right hk h.range.ap.le),
    h.even.mono hk⟩

lemma Mass.by_beta (h : Mass m w J C) (hc : ‖beta χ‖ ≤ K) :
    Mass m w (betaLoad χ J) (K*C) := by
  have hp (i) : ‖-(Channel.coeff i (beta χ))‖ ≤ K := by rw [norm_neg,coeff_abs]; exact hc
  exact ⟨fun i d => (h.smul _).lines i d,fun i => ((h.smul _).bound i).le
    (mul_le_mul_of_nonneg_right (hp i) h.nn)⟩

namespace Stage
variable (h : Stage a b η χ t κ w r K P Q J)
include h

lemma wp : 0 < κ*r/2 := half_pos (mul_pos h.scale h.range.rp)
lemma wk : w ≤ κ*r/2 := by linarith [h.spare,h.radius]
lemma base : Each (bigDegree b η) w P (K*amp r) := h.main.radius h.radius.le h.wk
lemma speed_w : Each (bigDegree b η) w Q (K*amp r^3) := h.speed.radius h.radius.le h.wk
lemma S : Mass (bigDegree b η) (κ*r/2) (slave a η χ P) (8*K^4 * η * amp r^3) := by
  have hh := ((h.main.third_bound h.wp.le a χ).three h.wp.le).smul (η:ℂ)
  apply hh.mono
  rw [Complex.norm_real,Real.norm_of_nonneg h.range.ep.le]
  have := h.toBudget.Kpos
  have := h.range.ap
  have := h.range.ep
  linarith only [mul_le_mul_of_nonneg_right h.third
    (show 0 ≤ η * K^3 * amp r^3 by positivity)]

lemma SD : Mass (bigDegree b η) w (slaveD a η χ P Q) (24*K^4 * η * amp r^5) := by
  have hh := ((h.base.thirdD_bound h.speed_w h.radius.le a χ).three h.radius.le).smul (η:ℂ)
  apply hh.mono
  rw [Complex.norm_real,Real.norm_of_nonneg h.range.ep.le]
  have := h.toBudget.Kpos
  have := h.range.ap
  have := h.range.ep
  linarith only [mul_le_mul_of_nonneg_right h.third
    (show 0 ≤ η * K^3 * amp r^5 by positivity)]

end Stage

end Scaled
end DelayedHopf
