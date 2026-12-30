module

public import HopfSolutions.Proof.ZeroDamping

/-! An explicit affine supersolution for a strongly damped zero component. -/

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

def tiltBarrier (p η r B y x : ℝ) :=
  (2*B/p) * (6/p*η + 3*(y-x))/r

lemma tilt_start {p : ℝ} (hp : 0 < p) (hq : p ≤ 1) (hb : 0 ≤ B)
    (hr : Range η r) (hxy : x ≤ y) : B*η ≤ tiltBarrier p η r B y x := by
  have he := hr.ep
  have hu := sub_nonneg.mpr hxy
  have hh : B ≤ 2*B/p := (le_div_iff₀ hp).mpr (by nlinarith)
  have hv : 1 ≤ 6/p := (le_div_iff₀ hp).mpr (by linarith)
  exact (mul_le_mul hh ((le_mul_of_one_le_left he.le hv).trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hu))) he.le (hb.trans hh)).trans
    (le_div_self (by positivity) hr.rp hr.cap)

lemma tilt_step {p : ℝ} (hp : 0 < p) (hq : p ≤ 1) (hb : 0 ≤ B) (he : 0 < η) (hr : 0 < r)
    (hs : s ≤ y) :
    -(p/η)*tiltBarrier p η r B y s + B*(1+3*(y-s)/η)/r ≤ -(2*B/p)*3/r := by
  unfold tiltBarrier
  have ht := mul_le_of_le_one_right (mul_nonneg hb he.le) hq
  have hh := mul_nonneg (mul_nonneg hb hp.le) (sub_nonneg.mpr hs)
  field_simp
  linarith only [ht,hh,mul_nonneg hb he.le]

lemma tilt {p : ℝ} {f : ℝ → ℝ} (hp : 0 < p) (hq : p ≤ 1) (hb : 0 ≤ B)
    (hr : Range η r) (hxy : x ≤ y) (hc : ContinuousOn f (Icc x y)) (hx : f x ≤ B*η)
    (hd : ∀ s ∈ Icc x y, Support f (Icc x y) s (-(p/η)*f s+B*(1+3*(y-s)/η)/r)) :
    f y ≤ (2*B/p*(6/p))*η/r := by
  have hh : f y ≤ tiltBarrier p η r B y y := by
    apply compare_le hc (show ContinuousOn (tiltBarrier p η r B y) (Icc x y) by
      unfold tiltBarrier; fun_prop) (hx.trans (tilt_start hp hq hb hr hxy)) hxy (-(p/η))
    intro s hs _
    have hv : HasDerivAt (tiltBarrier p η r B y) (-(2*B/p)*3/r) s := by
      convert (((((hasDerivAt_id' s).const_sub y).const_mul 3).const_add
        (6/p*η)).const_mul (2*B/p)).div_const r using 1
      · rfl
      ring
    refine ⟨_,_,hd s (Ioc_subset_Icc_self hs),hv.hasDerivWithinAt,?_⟩
    linarith only [tilt_step hp hq hb hr.ep hr.rp hs.2]
  simpa only [tiltBarrier,sub_self,mul_zero,add_zero,mul_assoc] using hh

def offset (a : Data) (η : ℝ) (X : Space) (J : Jet) (i : Channel) :=
  bottom η J i - forced a X i

def rawLoad (a : Data) (η χ : ℝ) (X : Space) (m : ℕ) (t c : ℂ) (i : Channel) (J U : Jet) :=
  second a η i c (project m (forced a X i)) + c • slowLoad a η χ t J i +
    defectLoad a η i c U

lemma offset_D (h : Route a b η χ χ₀ B X F G U V u z c I)
    (hs : s ∈ I) (i : Channel) (hd : d ≤ bigDegree b η) :
    let t := along z c s
    let R := defect a (Growth.coeff a b η χ X) U V t
    let f := offset a η X (U t) i
    HasDerivWithinAt (fun y => offset a η X (U (along z c y)) i d)
      (fast a η i c*f d + (second a η i c (project (bigDegree b η) f) d +
        rawLoad a η χ X (bigDegree b η) t c i (U t) R d)) I s := by
  have hh := (raw_D h hs i hd).sub_const (forced a X i d)
  dsimp only
  convert hh using 1
  · rfl
  simp only [offset,projected_sub (h.short hs),rawLoad,second,spatial_sub,Pi.add_apply,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

end ZeroMode
end DelayedHopf
