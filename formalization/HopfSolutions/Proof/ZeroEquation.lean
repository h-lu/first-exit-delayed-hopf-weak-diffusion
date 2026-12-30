module

public import HopfSolutions.Proof.ZeroForcing

/-! Exact zero-frequency evolution, including the defect on a changed characteristic. -/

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

def fast (a : Data) (η : ℝ) (i : Channel) (c : ℂ) := c*i.coeff a.Λ / (η:ℂ)

def slowLoad (a : Data) (η χ : ℝ) (t : ℂ) (J : Jet) (i : Channel) :=
  shift a η t • bottom η J i + loadPart η χ false J i 0

def defectLoad (a : Data) (η : ℝ) (i : Channel) (c : ℂ) (J : Jet) :=
  (Rebuild.change a i 0 c/(η:ℂ)^2) • J i 0

lemma low_eq (he : 0 < η) (hJ : Lines J) (a : Data) (χ : ℝ) (X : Space) (t c : ℂ)
    (i : Channel) (d : ℕ) :
    c/η * fastRhs a η χ X (Initial.sectionTime a η t) J i 0 d / (η:ℂ)^2 =
      fast a η i c*(bottom η J i d - forced a X i d) + second a η i c (bottom η J i) d +
        c*slowLoad a η χ t J i d := by
  have hv := Complex.ofReal_ne_zero.mpr he.ne'
  have hf : i.coeff (sourceTaylor a X d) = -(i.coeff a.Λ * forced a X i d) := by
    rw [source_exact,neg_neg]
  have hi : i.coeff a.Λ = a.p-i.coeff Complex.I := by
    cases i <;> simp [Channel.coeff,Data.Λ]
  have hg := scaled_cubic (n := 0) (q := false) he hJ (by simp [accepts]) i d
  simp only [fastRhs,hg,hf,fast,slowLoad,second,bottom,loadPart,Pi.smul_apply,Pi.add_apply,
    spatial,gradient,shift,smul_eq_mul,scale,Bool.false_eq_true,ite_false,Tracks.diffusion,
    eps,Complex.ofReal_pow,Int.cast_zero,ite_true,hi,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

lemma row_eq (ha : a.Valid) (he : 0 < η) (hJ : Lines (U t)) (hd : d ≤ m)
    (hc : c.re = 1) (χ : ℝ) (X : Space) (i : Channel) :
    let J := U t
    let R := defect a (params a η χ X m) U V t
    Tracks.grad a (params a η χ X m) U V t i 0 d c / (η:ℂ)^2 =
      fast a η i c*(bottom η J i d-forced a X i d) + second a η i c (bottom η J i) d +
        c*slowLoad a η χ t J i d + defectLoad a η i c R d := by
  rw [Rebuild.direction_eq ha he hd hc,add_div,low_eq he hJ]
  simp only [Rebuild.alongError,defectLoad,Pi.smul_apply,smul_eq_mul]
  ring

lemma raw_D (h : Route a b η χ χ₀ B X F G U V u z c I)
    (hs : s ∈ I) (i : Channel) (hd : d ≤ bigDegree b η) :
    let t := along z c s
    let J := U t
    let R := defect a (Growth.coeff a b η χ X) U V t
    HasDerivWithinAt (fun y => bottom η (U (along z c y)) i d)
      (fast a η i c*(bottom η J i d-forced a X i d) + second a η i c (bottom η J i) d +
        c*slowLoad a η χ t J i d + defectLoad a η i c R d) I s := by
  have ht := (h.deriv hs i 0 d).div_const ((η:ℂ)^2)
  rw [Growth.coeff,row_eq h.slice.room.valid h.slice.room.ep (h.lines hs) hd h.re] at ht
  exact ht

lemma bottom_short (hs : Short m J) (hd : m < d) (η : ℝ) (i : Channel) :
    bottom η J i d = 0 := by simp [bottom,hs i 0 d hd]

lemma projected_sub (hs : Short m J) (η : ℝ) (i : Channel) (f : Field.Series) :
    project m (bottom η J i - f) = bottom η J i - project m f := by
  funext d
  by_cases hd : d ≤ m
  · simp [project_at hd]
  simp [project_above (not_le.mp hd),bottom_short hs (not_le.mp hd)]


lemma change_bound (ha : a.Valid) (hc : ‖c‖ ≤ 3) (i : Channel) :
    ‖Rebuild.change a i 0 c‖ ≤ 4 := by
  rw [Rebuild.change,norm_div,Complex.norm_real,Real.norm_eq_abs]
  apply (div_le_self (abs_nonneg _) (velocity_norm ha i)).trans
  apply (abs_sub ..).trans
  linarith only [hc,Complex.abs_im_le_norm c,(velocity_slope ha i 0).2,ha.p_lt_one]

lemma defect_size (ha : a.Valid) (he : 0 < η) (hc : ‖c‖ ≤ 3)
    (hr : 0 < w) (hs : JetBound m w B J) (hb : B ≤ η^3) (i : Channel) :
    pnorm m w (defectLoad a η i c J) ≤ 4*η := by
  have hg : Mass m w J B := ⟨Rebuild.jet_lines hs hr,control hr.le hs⟩
  rw [defectLoad,pnorm_scale,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg he.le]
  apply (mul_le_mul (div_le_div_of_nonneg_right (change_bound ha hc i) (sq_nonneg η))
    ((hg.single hr.le i 0).trans hb) (pnorm_nn hr.le _ _) (by positivity)).trans_eq
  field_simp

lemma straight (h : Route a b η χ χ₀ B X F G U V u z (velocity a i 0) I)
    (hs : s ∈ I) (hd : d ≤ bigDegree b η) :
    let c := velocity a i 0
    let t := along z c s
    let J := U t
    HasDerivWithinAt (fun y => bottom η (U (along z c y)) i d)
      (fast a η i c*(bottom η J i d-forced a X i d) + second a η i c (bottom η J i) d +
        c*slowLoad a η χ t J i d) I s := by
  simpa only [defectLoad,Pi.smul_apply,smul_eq_mul,Rebuild.change,sub_self,Complex.ofReal_zero,
    zero_div,zero_mul,add_zero] using raw_D h hs i hd
end ZeroMode
end DelayedHopf
