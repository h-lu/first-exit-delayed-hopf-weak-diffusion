module

public import HopfSolutions.Proof.LateTrial

/-! The carrier residual has the extra integrable time factor required on the long horizontal leg. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open Contour Cells DiskFlow
variable {a : Data} {η B e χ h : ℝ} {p : Params} {U : Pair}
  {u : Trace} {t : ℂ} {j : ℤ} {i : Side}

namespace Frame
variable (q : Frame a η B e χ h p U)
include q


lemma square_trade (ht : t ∈ region a η B e) :
    η * (W a t)^2 ≤ Params.gain a B * delta a η (p.R a B) t := by
  have hh := trade q.ha q.base ht
  have hx := W_pos a t
  have hy := profile_pos a B
  have he := q.he
  have h₁ := mul_le_mul (W_max q.ha ht) hh hx.le hy.le
  have h₂ := (p.R_one a B).trans (min_control a (p.R_pos a B).le t)
  rw [Params.gain,delta,sq]
  calc
    _ ≤ η * (profile a B * (profile a B * duration a B * pace a t)) :=
      mul_le_mul_of_nonneg_left h₁ he.le
    _ ≤ _ := by
      have hh' := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right he.le h₂)
        ((mul_pos hx hx).le.trans h₁)
      unfold profile at *
      linarith only [hh']

lemma exp_le (ht : t ∈ region a η B e) :
    η * Real.exp (2*a.M*t.re) ≤ Params.gain a B * delta a η (p.R a B) t := by
  apply le_trans _ (q.square_trade ht)
  apply mul_le_mul_of_nonneg_left _ q.he.le
  rw [sq,W,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_nonneg (mul_pos q.ha.M_pos q.ha.p_pos).le (abs_nonneg t.im)]

lemma change_bound (hu : Invariant a η B e p U u) (ht : t ∈ region a η B e)
    (hi : index a η j = i.sign) :
    ‖react (scaled a η u) t j - react (pure a η U) t j‖ ≤
      (p.cubic a B*(1+embed (2*p.r)))*delta a η (p.R a B) t*W a t*E a η (p.b a η t) j := by
  have hj : index a η j ≠ 0 := by rw [hi]; cases i <;> norm_num [Side.sign]
  have hi := q.low ht hj
  have hs := s_pos q.he
  have hd := s_delta q.ha q.carriers.small (p.R_one a B) ht
  have h₁ : s η ^ 3 ≤ delta a η (p.R a B) t :=
    (pow_le_of_le_one hs.le ((s_small q.carriers.small).trans q.carriers.small.2)
      (by decide : (3:ℕ) ≠ 0)).trans hd
  have h₂ := mul_le_mul h₁ hi (low_pos ..).le (hs.le.trans hd)
  apply ((q.thirds hu ht).2 j).trans
  linarith only [mul_le_mul_of_nonneg_left h₂ (p.cubic_pos a B).le]

lemma rem_bound (hu : Invariant a η B e p U u) (ht : t ∈ region a η B e)
    (hi : index a η j = i.sign) :
    ‖remainder a η χ U u i j t‖ ≤
      p.remCost a B * delta a η (p.R a B) t * W a t * E a η (p.b a η t) j := by
  let w := E a η (p.b a η t) j
  have hx := ht.2.1.trans q.last.le
  have hw := W_pos a t
  have he := q.he
  have hp := p.hc
  have hv : 0 < w := E_pos ..
  have hc := carrierCost_pos p.hr p.hC
  have hk := patchCost_pos p.hr p.hC
  have hj : |index a η j| = 1 := hi ▸ sign_abs i
  have hu₁ := q.change_bound hu ht hi
  have hu₂ := q.carriers.leak q.strong hx (q.inside ht) hi
  have hb := norm_add_le_of_le hu₁ hu₂
  rw [sub_add_sub_cancel] at hb
  have hg := q.slope j hj _ (q.norm t ht)
  have hf := mul_le_mul_of_nonneg_left (q.carriers.slope hx (q.inside ht) j)
    (mul_pos hp he).le
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  have h₁ := mul_le_mul q.hβ hb (norm_nonneg _) zero_le_two
  have h₂ := mul_le_mul_of_nonneg_right hg (norm_nonneg (patch a η U t j))
  have h₃ := mul_le_mul_of_nonneg_left (q.square_trade ht)
    (by positivity : 0 ≤ carrierCost p.r p.C * W a t * w)
  have h₄ := mul_le_mul_of_nonneg_left (q.exp_le ht)
    (by positivity : 0 ≤ p.c * patchCost p.r p.C * W a t * w)
  unfold w at h₃ h₄
  unfold Params.remCost
  linarith only [h₁,h₂,hf,h₃,h₄]

end Frame

end Late
end DelayedHopf
