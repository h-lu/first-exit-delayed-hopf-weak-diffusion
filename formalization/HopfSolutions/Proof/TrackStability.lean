module

public import HopfSolutions.Proof.TrackLaw

/-! An inhomogeneous bound for linear growth with a loss of one angular power. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Tracks

open Passage Cells

variable {a : Data} {x y s r k c L M C D : ℝ} {v q z : ℂ} {f g : ℂ → ℂ}
variable {i : Channel} {n : ℤ} {d m : ℕ} {u w : Jet} {U V : ℂ → Jet} {S : Set ℂ}
variable {P : Problem}
variable {η χ A E : ℝ} {X : Space} {F : Trace}
variable {b : Coeff} {K : ℝ}
variable {G H : ℂ → Jet} {t : ℝ}
variable {R W R' : ℂ → Jet} {δ J : ℝ}

structure Growth (S : Set ℂ) (U R : ℂ → Jet) (L J : ℝ) : Prop where
  pos : 0 ≤ L
  nn : 0 ≤ J
  load : ∀ z ∈ S, ∀ M, Bound (U z) M → ∀ i n d,
    ‖R z i n d‖ ≤ (L*M+J)*freq n*sqTail n

def Graded (S : Set ℂ) (U : ℂ → Jet) (x k M : ℝ) :=
  ∀ z ∈ S, Bound (U z) (M*pace x k z.re)

variable (hs : Back a x y S) (h : Size a x y b c K)
  (hu : Law a x b S U G R) (hg : ∀ z ∈ S, z.re = x → Bound (G z) A)
  (hr : Growth S U R L J) (hA : 0 ≤ A)
include hs h hu hg hr hA

lemma improve (hM : 0 ≤ M) (hw : Graded S U x (rate c (L+1)) M) :
    Graded S U x (rate c (L+1)) (A+(M+J)/2) := by
  let k := rate c (L+1)
  have hk := rate_nn h.damp (L+1)
  have hL := hr.pos
  have hJ := hr.nn
  intro z hz i n d
  have hv := velocity_slope h.valid i n
  have hd := hs.sub hz
  have hn := sqTail_pos n
  rw [hu.eq z hz,out,add_mul,add_mul]
  apply (norm_add_le ..).trans
  apply add_le_add
  · have hp := (mul_pos h.damp (sq_pos_of_pos (freq_pos n))).le.trans (h.re i n)
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (kernel_bound hp hd.1)).trans
    exact (hg _ (hs.stays hz hv ⟨le_rfl,hd.1⟩) (hv.re ..)).mono
      (le_mul_of_one_le_right hA (pace_one hk hd.1)) i n d
  rw [mul_right_comm ((M+J)/2)]
  apply drive_bound hv hd (by positivity)
  intro r hh
  have hz' := hs.stays hz hv hh
  have hv' := hr.load _ hz' _ (hw _ hz') i n d
  rw [hv.re] at hv'
  apply hv'.trans
  have hp : 1 ≤ pace x k r := pace_one hk hh.1
  have hq := zero_lt_one.trans_le hp
  have hb := budget h.damp (L+1) n (h.re i n)
  have hm : L*(M*pace x k r)+J ≤ (L+1)*(M+J)*pace x k r := by
    linarith only [le_mul_of_one_le_right hJ hp,
      mul_nonneg (mul_nonneg hL hJ) hq.le,mul_nonneg hM hq.le]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (freq_pos n).le) hn.le).trans
  change _ ≤ _ * ((b.heat i n).re + k)*pace x k r
  change 2*(L+1)*freq n ≤ (b.heat i n).re + k at hb
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ (M+J)/2*sqTail n*pace x k r by positivity)]

theorem stability (hb : ∃ D ≥ (0:ℝ), ∀ z ∈ S, Bound (U z) D) :
    ∀ z ∈ S, Bound (U z) ((2*A+J)*pace x (rate c (L+1)) y) := by
  obtain ⟨D,hD,hd⟩ := hb
  let k := rate c (L+1)
  have hk := rate_nn h.damp (L+1)
  have hJ := hr.nn
  have hh (j : ℕ) : Graded S U x k (2*A+J+D*(1/2:ℝ)^j) := by
    induction j with
    | zero =>
      intro z hz
      exact (hd z hz).mono ((show D ≤ 2*A+J+D*(1/2:ℝ)^0 by norm_num; linarith).trans
        (le_mul_of_one_le_right (by positivity) (pace_one hk (hs.sub hz).1)))
    | succ j ih =>
      rw [show 2*A+J+D*(1/2:ℝ)^(j+1) = A+((2*A+J+D*(1/2:ℝ)^j)+J)/2 by rw [pow_succ]; ring]
      exact improve hs h hu hg hr hA (by positivity) ih
  intro z hz
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hv : Tendsto (fun j : ℕ => (2*A+J+D*(1/2:ℝ)^j)*pace x k y) atTop (𝓝 ((2*A+J)*pace x k y)) := by
    simpa using ((ht.const_mul D).const_add (2*A+J)).mul_const (pace x k y)
  intro i n d
  refine ge_of_tendsto (hv.mul_const (sqTail n)) (Eventually.of_forall fun j => ?_)
  exact (hh j z hz).mono (mul_le_mul_of_nonneg_left (pace_le hk (hs.sub hz).2.1)
    (by positivity)) i n d

end Tracks
end DelayedHopf
