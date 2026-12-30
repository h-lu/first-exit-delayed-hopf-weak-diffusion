module

public import HopfSolutions.Proof.OuterShift
public import HopfSolutions.Proof.TriangleRoom

/-! Within the closed time strip the only preimages of the cut have imaginary part plus or minus Y. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Outer

open DiskFlow Slit Carrier Taylor

variable {a : Data} {η χ χ₀ r R K B C D T δ ε s : ℝ} {t z w v : ℂ}
variable {i : Channel} {j : Side} {X : Space} {A : Waves} {W : Space → Factors}
variable {u b : State} {n k : ℕ}

open Passage

lemma height_nn (b : State) : 0 ≤ height b :=
  (by positivity : 0 ≤ 2*(‖b .plus‖+‖b .minus‖)).trans
    (Clock.speed_bounds (norm_nonneg _) (norm_nonneg _)).1

lemma cut (ha : a.Valid) (hs : |t.im| ≤ 3*a.Y/2) (h : ¬ Clear b (productTime a t)) :
    |t.im| = a.Y := by
  have hm := mul_pos zero_lt_two ha.M_pos
  have hy := ha.Y_pos
  have hh := height_nn b
  have hz : height b ≠ 0 := by
    intro he
    apply h
    rw [Clear,he,zero_smul]
    exact mem_zero zero_lt_one
  have ht : (2:ℂ)*a.M = ((2*a.M:ℝ):ℂ) := by push_cast; rfl
  rw [Clear,slit,mem_ofPred_eq,Complex.smul_im,Complex.smul_re,smul_eq_mul,smul_eq_mul,
    productTime,ht,Complex.div_ofReal_im,Complex.div_ofReal_re,Complex.neg_im,Complex.neg_re,
    Complex.exp_im,Complex.exp_re] at h
  push Not at h
  obtain ⟨hi,hr⟩ := h
  have hep : (((2*a.M:ℝ):ℂ) * t).im = 2*a.M*t.im := by simp [Complex.mul_im]
  rw [hep] at hi hr
  have he : Real.sin (2*a.M*t.im) = 0 := by
    simpa only [mul_eq_zero,hz,false_or,div_eq_zero_iff,neg_eq_zero,hm.ne',
      (Real.exp_pos _).ne',or_false] using hi
  obtain ⟨l,hl⟩ := Real.sin_eq_zero_iff.mp he
  have heq : t.im = l*a.Y := by
    rw [Data.Y,← mul_div_assoc,hl,mul_div_cancel_left₀ _ hm.ne']
  have hne : l ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero,zero_mul] at hl
    rw [← hl,Real.cos_zero,mul_one] at hr
    have hneg := mul_nonpos_of_nonneg_of_nonpos hh
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (Real.exp_pos (((2*a.M:ℝ):ℂ) * t).re).le) hm.le)
    linarith
  rw [heq,abs_mul,abs_of_pos hy,← Int.cast_abs] at hs ⊢
  have hn : |l| < 2 := by
    have hm : (↑|l|:ℝ) < 2 :=
      lt_of_mul_lt_mul_right (by linarith : (↑|l|:ℝ)*a.Y < 2*a.Y) hy.le
    exact_mod_cast hm
  have h1 : |l| = 1 := by have := abs_pos.mpr hne; omega
  rw [h1,Int.cast_one,one_mul]

def ceiling (a : Data) (δ : ℝ) (t : ℂ) :=
  2*a.M / Real.exp ((t.re+δ)*(2*a.M))

lemma clear_of_height (ha : a.Valid) (hd : 0 < δ)
    (hh : height b ≤ ceiling a δ t) : Clear b (productTime a t) := by
  apply disk_mem
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (height_nn _),norm_time ha]
  have hm := mul_pos zero_lt_two ha.M_pos
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hh (r_pos ha _).le)
  rw [ceiling,Carrier.r,div_mul_div_comm,div_lt_iff₀ (by positivity),one_mul,mul_comm _ (2*a.M)]
  exact (mul_lt_mul_iff_right₀ hm).mpr (Real.exp_lt_exp.mpr (by nlinarith))

def Away (a : Data) (δ : ℝ) (b : State) (t : ℂ) :=
  |t.im| ≤ 3*a.Y/2 ∧
    (a.p*δ ≤ |a.Y - abs t.im| ∨ height b ≤ ceiling a δ t)

lemma Away.clear (ha : a.Valid) (hd : 0 < δ) (h : Away a δ b t) :
    Clear b (productTime a t) := by
  rcases h.2 with hl|hl
  · by_contra hh
    rw [cut ha h.1 hh,sub_self,abs_zero] at hl
    exact (mul_pos ha.p_pos hd).not_ge hl
  exact clear_of_height ha hd hl

lemma Away.flip (h : Away a δ b t) : Away a δ b (conj t) := by
  simpa [Away,ceiling] using h

lemma away_closed (a : Data) (δ : ℝ) :
    IsClosed {x : Point | Away a δ (squares x.1) x.2} := by
  have hc : Continuous (fun x : Point => height (squares x.1)) :=
    height_cont.comp (by unfold squares; fun_prop)
  have hs := isClosed_le (show Continuous (fun x : Point => |x.2.im|) by fun_prop)
    (continuous_const (y := 3*a.Y/2))
  have hd := isClosed_le (continuous_const (y := a.p*δ))
    (show Continuous (fun x : Point => |a.Y - abs x.2.im|) by fun_prop)
  have ht : Continuous (fun x : Point => ceiling a δ x.2) := by
    unfold ceiling
    fun_prop (disch := intro; positivity)
  exact hs.inter (hd.union (isClosed_le hc ht))

end Outer
end DelayedHopf
