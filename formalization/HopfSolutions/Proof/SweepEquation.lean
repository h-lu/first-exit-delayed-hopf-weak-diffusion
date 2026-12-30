module

public import HopfSolutions.Proof.SweepJoin

/-! Zero-mode evolution with the translated forcing and the exact directional defect. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Passage Tracks Spectral Carrier Scaled Modal
open DelayedHopf.Growth hiding amp part
open Segment

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c ξ : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}

variable {n : ℤ}

open ZeroMode
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

open Rebuild

lemma direction_eq (ha : a.Valid) (he : 0 < η) (hd : d ≤ m) {v : ℂ} (hv : v.re = 1) :
    Tracks.grad a (param a η χ X ξ m) U V z i n d v =
      v/η*Modulated.rhs a η χ X ξ (Initial.sectionTime a η (z+delta a η X ξ)) (U z) i n d +
        alongError a v (defect a (param a η χ X ξ m) U V z) i n d := by
  let q₀ := param a η χ X ξ m
  have hp : drift q₀ z (U z) i n d =
      velocity a i n/η*Modulated.rhs a η χ X ξ (Initial.sectionTime a η (z+delta a η X ξ)) (U z) i n d :=
    Sweep.plain_exact he hd χ X ξ 0 z (U z) i n
  have hs := velocity_slope ha i n
  have h₁ := normalized hs.1
  have h₂ := normalized hv
  have hn := hs.ne
  rw [Tracks.grad,differential_apply,cross_apply,hv,Complex.ofReal_one,one_mul,mul_one,
    alongError,defect_entry,hp,change,Complex.ofReal_sub]
  let q := Modulated.rhs a η χ X ξ (Initial.sectionTime a η (z+delta a η X ξ)) (U z) i n d
  have hq : velocity a i n - v = Complex.I*((velocity a i n).im-v.im) := by
    linear_combination h₂ - h₁
  have hη : (η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  field_simp
  linear_combination q*hq

lemma low_eq (he : 0 < η) (hJ : Lines J) (a : Data) (χ : ℝ) (X : Space) (ξ : ℂ) (t c : ℂ)
    (i : Channel) (d : ℕ) :
    c/η * Modulated.rhs a η χ X ξ (Initial.sectionTime a η t) J i 0 d / (η:ℂ)^2 =
      fast a η i c*(bottom η J i d - Modulated.forced a X ξ i d) + second a η i c (bottom η J i) d +
        c*slowLoad a η χ t J i d := by
  have hv := Complex.ofReal_ne_zero.mpr he.ne'
  have hf : Modulated.supply a X ξ i d = -(i.coeff a.Λ * Modulated.forced a X ξ i d) := by
    rw [Modulated.source_exact,neg_neg]
  have hi : i.coeff a.Λ = a.p-i.coeff Complex.I := by
    cases i <;> simp [Channel.coeff,Data.Λ]
  have hg := scaled_cubic (n := 0) (q := false) he hJ (by simp [accepts]) i d
  simp only [Modulated.rhs,hg,hf,fast,slowLoad,ZeroMode.second,bottom,loadPart,Pi.smul_apply,Pi.add_apply,
    spatial,gradient,shift,smul_eq_mul,scale,Bool.false_eq_true,ite_false,Tracks.diffusion,
    eps,Complex.ofReal_pow,Int.cast_zero,ite_true,hi,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

lemma row_eq (ha : a.Valid) (he : 0 < η) (hJ : Lines (U t)) (hd : d ≤ m)
    (hc : c.re = 1) (χ : ℝ) (X : Space) (ξ : ℂ) (i : Channel) :
    let J := U t
    let R := defect a (param a η χ X ξ m) U V t
    Tracks.grad a (param a η χ X ξ m) U V t i 0 d c / (η:ℂ)^2 =
      fast a η i c*(bottom η J i d-Modulated.forced a X ξ i d) + second a η i c (bottom η J i) d +
        c*slowLoad a η χ (t+delta a η X ξ) J i d + defectLoad a η i c R d := by
  rw [Sweep.direction_eq ha he hd hc,add_div,low_eq he hJ]
  simp only [Rebuild.alongError,defectLoad,Pi.smul_apply,smul_eq_mul]
  ring

lemma raw_D (h : Route a b η χ χ₀ B X ξ F G U V u z c I)
    (hs : s ∈ I) (i : Channel) (hd : d ≤ bigDegree b η) :
    let t := along z c s
    let J := U t
    let R := defect a (Sweep.coeff a b η χ X ξ) U V t
    HasDerivWithinAt (fun y => bottom η (U (along z c y)) i d)
      (fast a η i c*(bottom η J i d-Modulated.forced a X ξ i d) + second a η i c (bottom η J i) d +
        c*slowLoad a η χ (t+delta a η X ξ) J i d + defectLoad a η i c R d) I s := by
  have ht := (h.deriv hs i 0 d).div_const ((η:ℂ)^2)
  rw [Sweep.coeff,row_eq h.slice.room.valid h.slice.room.ep (h.lines hs) hd h.re] at ht
  exact ht

lemma straight (h : Route a b η χ χ₀ B X ξ F G U V u z (velocity a i 0) I)
    (hs : s ∈ I) (hd : d ≤ bigDegree b η) :
    let c := velocity a i 0
    let t := along z c s
    let J := U t
    HasDerivWithinAt (fun y => bottom η (U (along z c y)) i d)
      (fast a η i c*(bottom η J i d-Modulated.forced a X ξ i d) + second a η i c (bottom η J i) d +
        c*slowLoad a η χ (t+delta a η X ξ) J i d) I s := by
  simpa only [defectLoad,Pi.smul_apply,smul_eq_mul,Rebuild.change,sub_self,Complex.ofReal_zero,
    zero_div,zero_mul,add_zero] using raw_D h hs i hd

end Sweep
end DelayedHopf
