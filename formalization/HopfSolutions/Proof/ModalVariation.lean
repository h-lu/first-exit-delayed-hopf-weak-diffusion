module

public import HopfSolutions.Proof.ModalAbsorb

/-! Variation of the linearized cubic on the full projected spatial disk. -/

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

open Taylor

lemma tangent_change (h : Mass m w J B) (g : Mass m w U B)
    (hd : Mass m w (J-U) C) (hv : Mass m w V H) (hw : 0 < w) :
    Mass m w (tangent J V - tangent U V) (6*B*C*H) := by
  have he : tangent J V - tangent U V =
      Tracks.triple V (J-U) J + Tracks.triple V U (J-U) + Tracks.triple (J-U) V J +
        Tracks.triple U V (J-U) + Tracks.triple (J-U) J V + Tracks.triple U (J-U) V := by
    rw [tangent,tangent,triple_sub2 hv.lines g.lines h.lines h.lines,
      triple_sub3 hv.lines g.lines g.lines h.lines,triple_sub1 g.lines hv.lines h.lines h.lines,
      triple_sub3 g.lines hv.lines g.lines h.lines,triple_sub1 g.lines h.lines hv.lines h.lines,
      triple_sub2 g.lines g.lines hv.lines h.lines]
    abel
  rw [he]
  have h₁ := (hv.triple hd h hw).add (hv.triple g hd hw) hw.le
  have h₂ := h₁.add (hd.triple hv h hw) hw.le
  have h₃ := h₂.add (g.triple hv hd hw) hw.le
  have h₄ := h₃.add (hd.triple h hv hw) hw.le
  exact (h₄.add (g.triple hd hv hw) hw.le).mono (le_of_eq (by ring))

lemma react_change (h : Each m w P B) (g : Each m w Q B) (hd : Each m w (P-Q) C)
    (hv : Each m w D H) (hw : 0 < w) (hc : ‖beta χ‖ ≤ K) :
    Each m w (react χ P D - react χ Q D) (K*(6*(4*B)*(4*C)*(4*H))) := by
  have hh := hd.one hw.le
  rw [duo_sub] at hh
  have ht := (tangent_change (h.one hw.le) (g.one hw.le) hh (hv.one hw.le) hw).by_beta hc
  intro i j
  simp only [Pi.sub_apply,react,← smul_sub]
  exact ht.single hw.le i (lane i j)

lemma react_size (h : Each m w P B) (hv : Each m w D H) (hw : 0 < w)
    (hc : ‖beta χ‖ ≤ K) :
    Each m w (react χ P D) (K*(3*(4*B)^2*(4*H))) := fun i j =>
  (((h.one hw.le).tangent (hv.one hw.le) hw).by_beta hc).single hw.le i (lane i j)

lemma flat_norm (w : ℝ) (m : ℕ) (z : ℂ) : pnorm m w (flat z) = ‖z‖ := by
  simp [pnorm,flat,apply_ite norm,ite_mul]

lemma flat_sub (z t : ℂ) : flat z-flat t = flat (z-t) := by
  funext d
  by_cases hd : d = 0 <;> simp [flat,hd]

def weight (η w r : ℝ) := Field.weight η r + w/r

lemma variation (h : Field.Interior a η χ W v X p t (κ*r) r K)
    (hκ : 0 < κ) (hr : 0 < r) (hw : w ∈ Icc 0 (κ*r/2)) (m : ℕ) :
    Each m w (Field.coefficients a η χ W v X p t - constant (Field.reference a η χ X t p))
      ((4/κ+1)*K*amp r*weight η w r) := by
  intro i j
  have h₁ := h.localData.self_of_nhds.size i j
  have hR := mul_pos hκ hr
  have hk : 0 ≤ K := by
    have he := (le_div_iff₀ (Real.sqrt_pos.mpr hr)).mp (h₁.nn hR)
    simpa using he
  have hu := h₁.variation hR hw m
  simp only [AddCircle.coe_zero,add_zero] at hu
  let y := model a η χ W v X t p i j
  change pnorm m w (Taylor.coef _ - flat _) ≤ _
  rw [← sub_add_sub_cancel _ (flat y)]
  apply (pnorm_add hw.1 ..).trans
  rw [flat_sub,flat_norm]
  apply (add_le_add hu (h.lead i j)).trans
  have hx := div_nonneg hw.1 hr.le
  have h₀ := (Field.weight_pos hr η).le
  have hA := amp_pos hr
  rw [show 2*w/(κ*r) = 2/κ*(w/r) by field_simp,show K/Real.sqrt r = K*amp r by rw [amp,div_eq_mul_inv]]
  unfold weight
  have h₂ := mul_nonneg (mul_nonneg hk hA.le) hx
  have h₃ := mul_nonneg (show 0 ≤ 1/κ*K*amp r by positivity) h₀
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  linarith only [h₂,h₃]

end Modal
end DelayedHopf
