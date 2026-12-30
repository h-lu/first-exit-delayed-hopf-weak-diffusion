module

public import HopfSolutions.Proof.ModalVariation

/-! Two-way estimates for the normalized eigenmodes on either inner disk. -/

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

structure Central (η χ r w K : ℝ) (z : ℂ) (v : Quad) (m : ℕ) (P : Field.Packet) : Prop where
  range : Range η r
  radius : 0 < w
  bound : 1 ≤ K
  phase : ‖beta χ‖ ≤ K
  diag : Field.Diag v z
  norm : ‖z‖ = r
  size : ∀ i j, ‖v i j‖ ≤ K*amp r
  model : Each m w P (K*amp r)
  change : Each m w (P-constant v) (K*amp r*weight η w r)

lemma central_data (h : Field.Interior a η χ W v X p t (κ*r) r C) (hr : Range η r)
    (hk : 0 < κ) (hw : w ∈ Ioc 0 (κ*r/2)) (hK : 1 ≤ K) (hc : ‖beta χ‖ ≤ K)
    (hC : 0 ≤ C) (h₁ : 2*C ≤ K) (h₂ : (4/κ+1)*C ≤ K) (m : ℕ) :
    Central η χ r w K (Field.distance a η χ X t p) (Field.reference a η χ X t p) m
      (Field.coefficients a η χ W v X p t) := by
  have ha := hr.ap.le
  have hh := Ioc_subset_Icc_self hw
  have ht := add_nonneg hr.w0.le (div_nonneg hh.1 hr.rp.le)
  refine ⟨hr,hw.1,hK,hc,h.diag,h.norm,fun i j => (h.cost i j).trans ?_,
    (model_size h.localData.self_of_nhds (mul_pos hk hr.rp) hh m).mono
      (mul_le_mul_of_nonneg_right h₁ ha),
    (variation h hk hr.rp hh m).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₂ ha) ht)⟩
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by linarith only [hC,h₁]) ha

namespace Central
variable (h : Central η χ r w K z v m P)
include h

lemma kp : 0 < K := zero_lt_one.trans_le h.bound
lemma nz : z ≠ 0 := norm_pos_iff.mp (h.norm.symm ▸ h.range.rp)
lemma positive : 0 < weight η w r :=
  add_pos_of_pos_of_nonneg h.range.w0 (div_nonneg h.radius.le h.range.rp.le)

lemma ref : Each m w (constant v) (K*amp r) := by
  intro i j
  rw [constant,flat_norm]
  exact h.size i j

lemma norm_inverse (i j) : ‖(v i j)⁻¹‖ ≤ 6*K/amp r := by
  have hi := h.diag i j
  have he : (v i j)⁻¹ = v i.other j * (-(6*z)) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_assoc,← Field.pair,hi]
    field_simp [h.nz]
  rw [he,norm_mul,norm_neg,norm_mul,Complex.norm_ofNat,h.norm]
  have hr := h.range.rp
  have ha := h.range.ap
  apply (mul_le_mul_of_nonneg_right (h.size i.other j) (by positivity : 0 ≤ 6*r)).trans_eq
  rw [eq_div_iff ha.ne']
  calc
    _ = 6*K*(amp r^2 * r) := by ring
    _ = _ := by rw [amp_sq hr,inv_mul_cancel₀ hr.ne',mul_one]

lemma div_bound (hd : Each m w D B) : Each m w (relative v D) (6*K/amp r*B) := by
  intro i j
  rw [relative,pnorm_scale]
  exact mul_le_mul (h.norm_inverse i j) (hd i j) (pnorm_nn h.radius.le _ _)
    ((norm_nonneg _).trans (h.norm_inverse i j))

lemma normalize (hd : Each m w D B) :
    total (pnorm m w) (coords χ v D) ≤ 4*(4*K*(6*K/amp r*B)) :=
  total_bound ((poly h.radius.le _).mixed (basis_le h.bound h.phase) (h.div_bound hd))

lemma restore (D : Field.Packet) :
    Each m w D (4*K^2*amp r*total (pnorm m w) (coords χ v D)) := by
  intro i j
  have hh := (poly h.radius.le m).recover h.bound h.phase (relative v D) i j
  have hv : D i j = v i j • relative v D i j := by
    rw [relative,smul_smul,mul_inv_cancel₀ (nonzero h.diag h.nz i j),one_smul]
  conv_lhs => rw [hv,pnorm_scale]
  exact (mul_le_mul (h.size i j) hh (pnorm_nn h.radius.le _ _)
    ((norm_nonneg _).trans (h.size i j))).trans_eq (by unfold coords; ring)

end Central

end Modal
end DelayedHopf
