module

public import HopfSolutions.Proof.ReturnTwoWay

/-! Cost of the second spatial derivative at the central point. -/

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

lemma at_zero (hw : 0 ≤ w) (hf : pnorm m w f ≤ B) : ‖f 0‖ ≤ B := by
  simpa only [pow_zero,mul_one] using (pnorm_point hw (Nat.zero_le _) f).trans hf

lemma square_bound (he : 0 < η) (hw : η ≤ w) (hf : pnorm m w f ≤ B) :
    ‖project m f 2‖ * η^2 ≤ B := by
  have hp := he.trans_le hw
  by_cases hd : 2 ≤ m
  · rw [project,ite_eq_left hd]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hw 2) (norm_nonneg _)).trans
      ((pnorm_point hp.le hd f).trans hf)
  rw [project,ite_eq_right hd,norm_zero,zero_mul]
  exact (pnorm_nn hp.le _ _).trans hf

lemma second_center (ha : a.Valid) (he : 0 < η) (hw : η ≤ w) (hf : pnorm m w f ≤ B)
    (hc : ‖c‖ ≤ 3) (i : Channel) :
    ‖second a η i c (project m f) 0‖ ≤ 6*unitCost a*B*η := by
  have hd : second a η i c (project m f) 0 =
      c*diffusion a η i * (2*project m f 2) := by
    simp [ZeroMode.second,spatial,gradient,one_add_one_eq_two]
  have hu := unit_pos ha
  rw [hd,norm_mul,norm_mul (2:ℂ),Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_right (second_norm ha he hc i) (by positivity :
    0 ≤ (2:ℝ)*‖project m f 2‖)).trans
  calc
    _ = 6*unitCost a*(‖project m f 2‖*η^2)*η := by ring
    _ ≤ _ := by have := square_bound he hw hf; gcongr

lemma radius (ht : t ∈ h.region) : η ≤ F.rad b η t.re :=
  (le_mul_of_one_le_left h.ep.le h.hr.Rgt.le).trans
    (rad_lower F h.hr.Rpos h.ep h.hr.spare ht.1.2.1)

lemma flat_diagonal (a : Data) (η χ : ℝ) (t : ℂ) (P : Field.Packet) (i : Channel)
    (f : Field.Series) :
    diagonalPart a η χ t P i f 0 =
      diagonalPart a η χ t P i (Taylor.flat (f 0)) 0 := by
  simp [diagonalPart,ZeroMode.mix,Rebuild.times,Taylor.flat]

lemma flat_off (χ : ℝ) (P : Field.Packet) (i : Channel) (f : Field.Series) :
    offPart χ P i f 0 = offPart χ P i (Taylor.flat (f 0)) 0 := by
  simp [offPart,ZeroMode.mix,Rebuild.times,Taylor.flat]

end ReturnMap
end DelayedHopf
