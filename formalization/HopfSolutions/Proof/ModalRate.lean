module

public import HopfSolutions.Proof.ModalReference

/-! A scalar upper differential inequality for the relative carrier norm. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Modal

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp
open scoped DelayedHopf.Field

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}

variable {s u M L : ℝ} {c : ℂ} {I : Set ℝ} {Y₀ : ℝ → Field.Packet}
variable {E D : Field.Packet} {F : Frame} {H₀ : ℝ → Quad}

def sourceCost (K : ℝ) := 24*K^4 + 9216*K^6 + 6*K^2
def rateCost (K : ℝ) := 16*K*sourceCost K

lemma source_pos (hk : 0 < K) : 0 < sourceCost K := by unfold sourceCost; positivity
lemma rate_pos (hk : 0 < K) : 0 < rateCost K := mul_pos (by positivity) (source_pos hk)

lemma weight_ge (hr : Range η r) (hw : 0 ≤ w) : Field.weight η r ≤ weight η w r :=
  le_add_of_nonneg_right (div_nonneg hw hr.rp.le)

lemma weight_unit (hr : Range η r) (hw : 0 ≤ w) : 1 ≤ weight η w r / r :=
  (le_div_iff₀ hr.rp).mpr (by rw [one_mul]; exact
    (Field.weight_radius hr.rp hr.cap _).trans (weight_ge hr hw))

lemma source_ineq (hr : Range η r) (hw : 0 ≤ w) (hk : 0 < K) (hl : 0 ≤ L) :
    let B := 4*K^2*amp r*L
    6*K/amp r*(K*B + K*(6*(4*(K*amp r))*(4*(K*amp r*weight η w r))*(4*B)) +
      K*price η r) ≤ sourceCost K * (weight η w r/r) * (L+η/r) := by
  have ha := hr.ap
  have hx := hr.rp
  have he := hr.ep
  have hh := weight_unit hr hw
  have hu := mul_le_mul_of_nonneg_left hh (show 0 ≤ K^4*L by positivity)
  have hv := mul_le_mul_of_nonneg_left (weight_ge hr hw)
    (show 0 ≤ K^2*η/r^2 by positivity)
  have hp : 0 ≤ weight η w r/r := zero_le_one.trans hh
  have h₁ := mul_nonneg (show 0 ≤ (24*K^4+9216*K^6) * (η/r) by positivity) hp
  have h₂ := mul_nonneg (show 0 ≤ 6*K^2*L by positivity) hp
  have hz : 6*K/amp r*(K*price η r) = 6*K^2*η/r^2*Field.weight η r := by
    unfold price
    rw [show amp r^5 = (amp r^2)^2 * amp r by ring,amp_sq hx]
    field_simp
  dsimp only
  rw [mul_add _ _ (K*price η r),hz,mul_add]
  have h₃ (C : ℝ) : 6*K/amp r * (C * amp r) = 6*K*C := by field_simp
  have h₄ (C : ℝ) : 6*K/amp r * (C * amp r^3) = 6*K*C/r := by
    rw [show amp r^3 = amp r^2 * amp r by ring,amp_sq hx]
    field_simp
  have hb := h₃ (K*(4*K^2*L))
  have hc := h₄ (K*(6*(4*K)*(4*(K*weight η w r))*(4*(4*K^2*L))))
  unfold sourceCost
  simp only [div_eq_mul_inv,← inv_pow] at hu hv h₁ h₂ hb hc ⊢
  linarith only [hu,hv,h₁,h₂,hb,hc]


lemma Central.source (h : Central η χ r w K z v m P)
    (hl : ‖a.lam‖ ≤ K) (hd : Each m w E (K*price η r)) (D : Field.Packet) :
    Each m w (relative v (remainder a χ v P D E))
      (sourceCost K * (weight η w r/r) *
        (total (pnorm m w) (coords χ v D) + η/r)) := by
  have hh := h.restore D
  have ht := react_change h.model h.ref h.change hh h.radius h.phase
  refine (h.div_bound ?_).mono (source_ineq h.range h.radius.le h.kp
    ((poly h.radius.le m).sum_nn (coords χ v D)))
  intro i j
  apply (pnorm_add h.radius.le ..).trans
  apply add_le_add _ (hd i j)
  apply (pnorm_add h.radius.le ..).trans
  rw [pnorm_scale,coeff_abs]
  exact add_le_add (mul_le_mul hl (hh i j) (pnorm_nn h.radius.le _ _) h.kp.le) (ht i j)

lemma amplitude_rate (h : Room a b η) (hs : s ∈ I) (hr : ∀ y ∈ I, y ≤ F.right)
    (hf : spatialFloor a b.Cstar K ≤ b.Rstar)
    (hc : Central η χ r (F.rad b η s) K z (H₀ s) (bigDegree b η) P)
    (hh : CentralD χ H₀ s z) (hu : Evolution a η χ (bigDegree b η) P E Y₀ I s)
    (hl : ‖a.lam‖ ≤ K) (hd : Each (bigDegree b η) (F.rad b η s) E (K*price η r)) :
    let f := amplitude b η χ F H₀ Y₀
    Support f I s (rayRate z * f s + rateCost K * (weight η (F.rad b η s) r/r) * (f s + η/r)) := by
  apply (inner_support h hs hr hc.bound hc.phase hf hc.diag hc.nz hh hu
    (hc.source hl hd (Y₀ s))).le
  unfold amplitude rateCost
  exact le_of_eq (by ring)
end Modal
end DelayedHopf
