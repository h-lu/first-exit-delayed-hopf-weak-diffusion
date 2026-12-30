module

public import HopfSolutions.Proof.LateSolution

/-! Parity of balanced cells under convolution. A carry costs an exponentially small tail. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open Cells Wiener
variable {a : Data} {η r b d x y : ℝ} {i j k l : ℤ} {f g : ℤ → ℂ}

lemma carry_size (hn : 0 < N a η)
    (h : index a η (i+j) ≠ index a η i+index a η j) :
    (N a η:ℝ) ≤ 2*(depth a η i+depth a η j) := by
  have hx : off a η i + off a η j ∉ offsets a η := by
    intro hm
    apply h
    have he : (index a η i+index a η j)*N a η + (off a η i+off a η j) = i+j := by
      linarith only [decomp hn i,decomp hn j]
    exact he ▸ index_at hm (index a η i+index a η j)
  have hu := away hn hx
  unfold depth
  push_cast at hu
  linarith only [hu,abs_add_le (off a η i:ℝ) (off a η j:ℝ)]

lemma weight_slip (hn : 0 < N a η) (hr : b ≤ r)
    (hd : Real.exp (-((r-b)/2)*(N a η:ℝ)) ≤ d)
    (h : index a η (i+j) ≠ index a η i+index a η j) :
    E a η r i * E a η r j ≤ d*(E a η b i*E a η b j) := by
  have hs := mul_le_mul_of_nonneg_left (carry_size hn h) (sub_nonneg.mpr hr)
  apply le_trans _ (mul_le_mul_of_nonneg_right hd (mul_pos (E_pos ..) (E_pos ..)).le)
  unfold E
  rw [mul_mul_mul_comm,mul_mul_mul_comm (Real.exp (-b*depth a η i)),← mul_assoc (Real.exp _)]
  apply mul_le_mul_of_nonneg_right _ (mul_pos (bare_pos ..) (bare_pos ..)).le
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [hs]

structure Grade (a : Data) (η r d : ℝ) (k : ℤ) (x : ℝ) (f : ℤ → ℂ) : Prop where
  pos : 0 < x
  all : ∀ i, ‖f i‖ ≤ x*E a η r i
  small : ∀ i, (index a η i)%2 ≠ k%2 → ‖f i‖ ≤ x*d*E a η r i

lemma Grade.reduce (hf : Grade a η r d k x f) (hd : 0 ≤ d) (hr : b ≤ r) :
    Grade a η b d k x f :=
  ⟨hf.pos,fun i => (hf.all i).trans (mul_le_mul_of_nonneg_left (E_mono hr ..) hf.pos.le),
    fun i hi => (hf.small i hi).trans
      (mul_le_mul_of_nonneg_left (E_mono hr ..) (mul_nonneg hf.pos.le hd))⟩

lemma Grade.star (hf : Grade a η r d k x f) (hn : 0 < N a η) (hr : 0 ≤ r) :
    Grade a η r d k x (fun i => conj (f (-i))) := by
  have hw := E_cover hn hr
  refine ⟨hf.pos,fun i => ?_,fun i hi => ?_⟩
  · simpa only [RCLike.norm_conj,hw.even] using hf.all (-i)
  have hh : index a η (-i)%2 ≠ k%2 := by rw [idx_neg hn]; omega
  simpa only [RCLike.norm_conj,hw.even] using hf.small (-i) hh

lemma Grade.point (hf : Grade a η r d k x f) (hg : Grade a η r d l y g)
    (hn : 0 < N a η) (hr : b ≤ r) (hd : Real.exp (-((r-b)/2)*(N a η:ℝ)) ≤ d)
    (h : index a η (i+j)%2 ≠ (k+l)%2) :
    ‖f i*g j‖ ≤ x*y*d * (E a η b i * E a η b j) := by
  have hx := hf.pos
  have hy := hg.pos
  have hp := (Real.exp_pos _).trans_le hd
  have hh := hf.reduce hp.le hr
  have hi := hg.reduce hp.le hr
  rw [norm_mul]
  rcases eq_or_ne (index a η i%2) (k%2) with h₁ | h₁
  · rcases eq_or_ne (index a η j%2) (l%2) with h₂ | h₂
    · apply (mul_le_mul (hf.all _) (hg.all _) (norm_nonneg _) ((norm_nonneg _).trans (hf.all i))).trans
      rw [mul_mul_mul_comm x,mul_assoc (x*y)]
      exact mul_le_mul_of_nonneg_left (weight_slip hn hr hd (by omega)) (by positivity)
    exact (mul_le_mul (hh.all _) (hi.small _ h₂) (norm_nonneg _)
      ((norm_nonneg _).trans (hh.all _))).trans_eq (by ring)
  exact (mul_le_mul (hh.small _ h₁) (hi.all _) (norm_nonneg _)
    ((norm_nonneg _).trans (hh.small _ h₁))).trans_eq (by ring)

lemma Grade.product (hf : Grade a η r d k x f) (hg : Grade a η r d l y g)
    (hn : 0 < N a η) (hb : 0 ≤ b) (hr : b ≤ r)
    (hd : Real.exp (-((r-b)/2)*(N a η:ℝ)) ≤ d) :
    Grade a η b d (k+l) (x*y*alg) (conv f g) := by
  have hw := E_cover hn hb
  have hp := (Real.exp_pos _).trans_le hd
  refine ⟨mul_pos (mul_pos hf.pos hg.pos) alg_pos,hw.conv hf.pos.le hg.pos.le
    (hf.reduce hp.le hr).all (hg.reduce hp.le hr).all,fun n hh => ?_⟩
  have ht := (hw.fiber n).mul_left (x*y*d)
  have hu (p : Fiber n) :
      ‖f p.val.1*g p.val.2‖ ≤ x*y*d*(E a η b p.val.1*E a η b p.val.2) :=
    hf.point hg hn hr hd (by rwa [fiber_sum p])
  rw [conv_fiber]
  exact ((ht.summable.of_norm_bounded hu).hasSum.norm_le_of_bounded ht hu).trans
    ((mul_le_mul_of_nonneg_left (hw.prod n)
      (mul_pos (mul_pos hf.pos hg.pos) hp).le).trans_eq (by unfold alg; ring))


def cubeMass (x : ℝ) := x*x*alg*x*alg
lemma cubeMass_pos (hx : 0 < x) : 0 < cubeMass x := by
  have := alg_pos
  unfold cubeMass
  positivity

lemma small_even (h : Even i) : |i| ≠ 1 := by
  rw [Int.even_iff] at h
  rcases le_total 0 i with hi|hi
  · rw [abs_of_nonneg hi]
    omega
  rw [abs_of_nonpos hi]
  omega

lemma Grade.cube {u : Trace} {t : ℂ}
    (hu : Grade a η r d 1 x (u t)) (hv : Grade a η r d 1 x (u (conj t)))
    (hn : 0 < N a η) (hr : 0 < r) (hd : Real.exp (-(r/8)*(N a η:ℝ)) ≤ d)
    (hj : Even (index a η j)) :
    ‖react u t j‖ ≤ cubeMass x*d*E a η (r/4) j := by
  have hN : 0 < (N a η:ℝ) := by exact_mod_cast hn
  have hd₁ : Real.exp (-((r-r/2)/2)*(N a η:ℝ)) ≤ d :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hN.le)).trans hd
  have hd₂ : Real.exp (-((r/2-r/4)/2)*(N a η:ℝ)) ≤ d := by
    rw [show (r/2-r/4)/2 = r/8 by ring]
    exact hd
  have hm := hu.product (hv.star hn hr.le) hn (by positivity) (by linarith) hd₁
  have hs := (Real.exp_pos _).trans_le hd
  apply (hm.product (hu.reduce hs.le (half_le_self hr.le)) hn (by positivity)
    (by linarith) hd₂).small
  rw [Int.even_iff] at hj
  omega

lemma eta_s (he : η ∈ Ioc 0 1) : η^2 ≤ s η := by
  rw [← s_eq he.1]
  exact mul_le_of_le_one_left (s_pos he.1).le (Real.sqrt_le_one.mpr he.2)

lemma slip {v : ℝ} (hn : 0 < N a η) (he : η ∈ Ioc 0 1) (hs : strong a η v)
    (hr : v ≤ r) (hd : s η ≤ d) : Real.exp (-r*(N a η:ℝ)) ≤ d := by
  have hN : 0 < (N a η:ℝ) := by exact_mod_cast hn
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) hN.le)).trans
    ((hs.at_most he (by omega : 2 ≤ order a+4)).trans ((eta_s he).trans hd))

end Late
end DelayedHopf
