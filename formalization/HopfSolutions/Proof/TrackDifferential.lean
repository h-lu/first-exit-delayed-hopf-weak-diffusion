module

public import HopfSolutions.Proof.TrackSides

/-! The real Fréchet derivative from oblique and vertical increments, up to all three edges. -/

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
variable {p u₀ u₁ w₀ w₁ : ℂ} {h : ℂ → ℂ} {ε : ℝ}

lemma segment_distance (ha : a.Valid) (hv : Slope a v) (hu : dist u₀ z < ε)
    (hw : dist w₀ z < ε) (hr : r ∈ Icc u₀.re w₀.re) : dist (along w₀ v r) z < 5*ε := by
  have hm : ‖w₀-u₀‖ < 2*ε := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right w₀ u₀ z]
  have h : w₀.re-r ≤ 2*ε := by
    have hh := Complex.re_le_norm (w₀-u₀)
    rw [Complex.sub_re] at hh
    linarith [hr.1]
  apply lt_of_le_of_lt (dist_triangle _ w₀ _)
  rw [along,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hr.2)]
  linarith [mul_le_mul_of_nonneg_left (hv.bound ha) (sub_nonneg.mpr hr.2)]

lemma Sides.derivative (hs : Back a x y S) (ha : a.Valid) (hv : Slope a v)
    (hd : Sides x v S f g h C) (hz : z ∈ S) :
    HasFDerivWithinAt f (differential v (g z) (h z)) S z := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  let e := ε/5
  have hp : 0 < e := by unfold e; positivity
  obtain ⟨s,hs',hg⟩ := Metric.continuousWithinAt_iff.mp (hd.alongCont z hz) e hp
  obtain ⟨r,hr,hh⟩ := Metric.continuousWithinAt_iff.mp (hd.vertCont z hz) e hp
  let d := min r (s/5)
  have hD : 0 < d := lt_min hr (by positivity)
  have h0 : dist z z < d := by simpa
  have hc : Continuous (fun w : ℂ => C*(2*‖w-z‖)) := by fun_prop
  have hc' := (hc.continuousWithinAt (x := z) (s := S)).eventually
    (gt_mem_nhds (by simpa using hp : (fun w : ℂ => C*(2*‖w-z‖)) z < e))
  have h₀ {u w : ℂ} (hu : u ∈ S) (hw : w ∈ S)
      (hu' : dist u z < d) (hw' : dist w z < d) (hle : u.re ≤ w.re)
      (hn : C*(2*‖w-u‖) < e) :
      ‖f w-f u-differential v (g z) (h z) (w-u)‖ ≤ ε*‖w-u‖ := by
    rw [show ε=5*e by unfold e; ring]
    refine hd.ordered hs ha hv hu hw hle hp hn.le ?_ ?_
    · intro r h'
      rw [← dist_eq_norm]
      have hm := hs.stays hw hv (r := r) ⟨(hs.sub hu).1.trans h'.1,h'.2⟩
      exact (hg hm ((segment_distance ha hv hu' hw' h').trans_le
        (by linarith [show d ≤ s/5 from min_le_right ..]))).le
    rw [← dist_eq_norm]
    exact (hh hu (hu'.trans_le (min_le_left ..))).le
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hD),hc']
    with w hw hw' hn
  rcases le_total z.re w.re with h₁|h₁
  · exact h₀ hz hw h0 hw' h₁ hn
  have h₂ := h₀ hw hz hw' h0 h₁ (by rw [norm_sub_rev]; exact hn)
  rw [norm_sub_rev z w,← neg_sub w z,map_neg,← neg_sub (f w) (f z),
    neg_sub_neg,norm_sub_rev] at h₂
  exact h₂

end Tracks
end DelayedHopf
