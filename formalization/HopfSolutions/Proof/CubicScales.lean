module

public import HopfSolutions.Proof.BlendError

/-! Cubic estimates preserving the low frequency power and the carrier factor in the error. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open Cells DiskFlow
variable {p w : ℤ → ℝ} {x y z K M L d : ℝ} {u v : Trace} {t : ℂ}

def thirdCost (K L M : ℝ) := cost K L (cost K L M M) M

lemma thirdCost_pos (hk : 0 < K) (hl : 0 < L) (hm : 0 < M) : 0 < thirdCost K L M :=
  cost_pos hk hl (cost_pos hk hl hm hm) hm

lemma Contrast.cube (h : Cells.Mixed p w K) (hx : Scales L x y z)
    (hu : Contrast p w x y z M (u t) (v t))
    (hv : Contrast p w x y z M (u (conj t)) (v (conj t))) (hd : x ≤ d) (he : z ≤ d) :
    Blend p w (react u t) (thirdCost K L M*x^3) (thirdCost K L M*y) ∧
    Blend p w (react u t-react v t) (thirdCost K L M*x^3) (thirdCost K L M*d*y) := by
  have hh := hu.product h hx hx (hv.star h)
  have hi := hh.product h (hx.mul hx) hx hu
  have hj := hh.final_delta h (hx.mul hx) hx hu
    ((mul_le_of_le_one_right hx.low.1 hx.low.2).trans hd) hd he
  rw [show x^3 = x*x*x by ring]
  exact ⟨hi.all,hj⟩

lemma scales (hx : x ∈ Icc 0 1) (hy : 0 ≤ y) (hl : 1 ≤ L) (hh : y ≤ L) (hd : x ≤ d) :
    Scales L x y (min y d) := by
  refine ⟨hl,hx,hh,⟨le_min hy (hx.1.trans hd),min_le_left ..⟩,?_⟩
  rcases le_total y d with h|h
  · rw [min_eq_left h]
    exact mul_le_mul_of_nonneg_right (hx.2.trans hl) hy
  rw [min_eq_right h,mul_comm]
  exact mul_le_mul hh hd hx.1 (zero_le_one.trans hl)

variable {a : Data} {η B e R : ℝ}

def delta (a : Data) (η R : ℝ) (t : ℂ) := η*control a R t*pace a t
def ceiling (a : Data) (B : ℝ) := 1+profile a B

lemma ceiling_one (a : Data) (B : ℝ) : 1 ≤ ceiling a B :=
  le_add_of_nonneg_right (profile_pos ..).le

lemma s_delta (ha : a.Valid) (he : η ∈ Ioc 0 1)
    (hR : 1 ≤ R) (ht : t ∈ region a η B e) : s η ≤ delta a η R t := by
  have hx := hR.trans (min_control a (zero_le_one.trans hR) t)
  exact mul_le_mul (le_mul_of_one_le_right he.1.le hx) (pace_lower ha he ht)
    (Real.sqrt_nonneg _) (mul_nonneg he.1.le (zero_le_one.trans hx))

lemma late_scales (ha : a.Valid) (he : η ∈ Ioc 0 1)
    (hR : 1 ≤ R) (ht : t ∈ region a η B e) :
    Scales (ceiling a B) (s η) (W a t) (min (W a t) (delta a η R t)) :=
  scales ⟨(s_pos he.1).le,(s_small he).trans he.2⟩ (W_pos ..).le (ceiling_one ..)
    ((W_max ha ht).trans (le_add_of_nonneg_left zero_le_one)) (s_delta ha he hR ht)

lemma delta_conj (a : Data) (η R : ℝ) (t : ℂ) : delta a η R (conj t) = delta a η R t := rfl

lemma pace_trade (ha : a.Valid) (hb : 0 < B) (ht : t ∈ region a η B e) :
    (1+‖t‖)*W a t ≤ profile a B*duration a B*pace a t := by
  have hh := pace_length ha hb ht
  have hp := profile_pos a B
  have hw := pace_pos a t
  exact (mul_le_mul_of_nonneg_left (pace_weight ha hb ht) (by positivity : 0 ≤ 1+‖t‖)).trans
    (by linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hp.le hw.le)])

lemma trade (ha : a.Valid) (hb : 0 < B) (ht : t ∈ region a η B e) :
    W a t ≤ profile a B*duration a B*pace a t :=
  (le_mul_of_one_le_left (W_pos ..).le (le_add_of_nonneg_right (norm_nonneg _))).trans
    (pace_trade ha hb ht)

end Late
end DelayedHopf
