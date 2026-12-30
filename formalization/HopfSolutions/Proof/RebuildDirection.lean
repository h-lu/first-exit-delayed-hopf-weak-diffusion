module

public import HopfSolutions.Proof.RebuildTwice

/-! Changing a time characteristic by its exact defect term, including the two tilted zero modes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Rebuild

open Growth Tracks Passage Spectral Wiener Cells

variable {a : Data} {b : Setup} {η χ r R Z x y t s A B C D K : ℝ}
variable {m d k : ℕ} {i : Channel} {n j : ℤ} {X : Space} {P Q : ℕ → ℂ}
variable {p q : ℤ → ℂ} {u v : Jet} {J W : ℂ → Jet} {z w : ℂ}
variable {N₀ : ℤ} {F G H : ℕ → ℤ → ℂ}
variable {c : Coeff} {χ₀ : ℝ} {T : Frame} {G₀ : Trace}

def change (a : Data) (i : Channel) (n : ℤ) (v : ℂ) :=
  (((v.im-(velocity a i n).im):ℝ):ℂ) / velocity a i n

def alongError (a : Data) (v : ℂ) (u : Jet) : Jet :=
  fun i n d => change a i n v * u i n d

lemma change_le (ha : a.Valid) (i n) : ‖change a i n 1‖ ≤ 1 := by
  have ht := velocity_slope ha i n
  have hv : 1 ≤ ‖velocity a i n‖ := ht.1 ▸ Complex.re_le_norm (velocity a i n)
  rw [change,norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.one_im,zero_sub,abs_neg]
  exact div_le_one_of_le₀ (ht.2.trans (ha.p_lt_one.le.trans hv)) (norm_nonneg _)

lemma normalized {v : ℂ} (hv : v.re = 1) : 1+Complex.I*v.im = v := by
  apply Complex.ext <;> simp [hv]

lemma direction_eq (ha : a.Valid) (he : 0 < η) (hd : d ≤ m) {v : ℂ} (hv : v.re = 1) :
    Tracks.grad a (params a η χ X m) J W z i n d v =
      v/η*fastRhs a η χ X (Initial.sectionTime a η z) (J z) i n d +
        alongError a v (defect a (params a η χ X m) J W z) i n d := by
  let c := params a η χ X m
  have hp : drift c z (J z) i n d =
      velocity a i n/η*fastRhs a η χ X (Initial.sectionTime a η z) (J z) i n d :=
    plain_exact he hd χ X 0 z (J z) i n
  have hs := velocity_slope ha i n
  have h₁ := normalized hs.1
  have h₂ := normalized hv
  have hn := hs.ne
  rw [Tracks.grad,differential_apply,cross_apply,hv,Complex.ofReal_one,one_mul,mul_one,
    alongError,defect_entry,hp,change,Complex.ofReal_sub]
  let q := fastRhs a η χ X (Initial.sectionTime a η z) (J z) i n d
  have hq : velocity a i n - v = Complex.I*((velocity a i n).im-v.im) := by
    linear_combination h₂ - h₁
  have hη : (η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  field_simp
  linear_combination q*hq

lemma alongError_bound (ha : a.Valid) (hr : 0 ≤ r) (hu : JetBound m r A u) :
    JetBound m r A (alongError a 1 u) := by
  apply from_finite hr
  · intro i n d hd
    rw [alongError,short_iff.mpr hu.1 i n d hd,mul_zero]
  intro S
  apply le_trans _ (finite_of hr hu S)
  apply Finset.sum_le_sum
  intro n _
  rw [jet_eq,jet_eq]
  have h (i : Channel) : pnorm m r (alongError a 1 u i n) ≤ pnorm m r (u i n) := by
    apply pnorm_le hr
    intro d _
    rw [alongError,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (change_le ha i n)
  exact add_le_add (mul_le_mul_of_nonneg_left (h _) (freq_pos _).le)
    (mul_le_mul_of_nonneg_left (h _) (freq_pos _).le)


def realD (a : Data) (c : Coeff) (J W : ℂ → Jet) (x : ℝ) : Jet :=
  fun i n d => Tracks.grad a c J W x i n d 1

lemma realD_bound (ha : a.Valid)
    (hd : Bound (drift c t (J t)) A) (hw : Bound (W t) B) :
    Bound (realD a c J W t) (A+B) := by
  intro i n d
  rw [realD,Tracks.grad,differential_real,add_mul]
  apply (norm_sub_le ..).trans
  apply add_le_add (hd i n d)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((velocity_slope ha i n).2.trans ha.p_lt_one.le)).trans (hw i n d)

lemma realD_uniform (hs : Size a x y c A B)
    (hr : Regular a x c (triangle a x y) J W) (hh : Smooth (triangle a x y) J) :
    ∃ C, ∀ t ∈ Icc x y, Bound (realD a c J W t) C := by
  have hb : Back a x y (triangle a x y) := ⟨Subset.rfl,fun hz hv => hv.back hz⟩
  obtain ⟨M,_,hm⟩ := (hs.drift_good hb hr.good hh).bounded
  obtain ⟨L,_,hl⟩ := hr.var.bounded
  exact ⟨M+L,fun t ht => realD_bound hs.valid
    (hm _ (axis hs.valid ht)) (hl _ (axis hs.valid ht))⟩

end Rebuild
end DelayedHopf
