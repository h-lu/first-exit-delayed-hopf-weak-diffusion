module

public import HopfSolutions.Proof.SectorTime

/-! Uniform control of the remainder in the incoming logarithms in physical complex time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sector

open Carrier Slit Hyperbolic

variable {a : Data} {T x θ c B : ℝ} {u : State}

lemma ell_zero (q : LogPair u T) {i : Side} (hw : q.weight i = 1) :
    q.ell i 0 = 2 * (Real.log ‖u i‖:ℂ) := by
  have hc : conj (q.ell i 0) = q.ell i 0 := by
    rw [← q.reflect i 0 (mem_zero q.pos),map_zero]
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp hc
  have he := q.exp_eq i 0 (mem_zero q.pos)
  rw [hw,one_mul,q.init,hr,← Complex.ofReal_exp,← Complex.ofReal_pow] at he
  have hh := Complex.ofReal_injective he
  have h := congrArg Real.log hh
  rw [Real.log_exp,Real.log_pow] at h
  rw [hr, h]
  push_cast
  rfl

def error (a : Data) (x : ℝ) (d y : ℂ) :=
  y - (-Complex.log (6*d) - 2*a.M*x)

lemma uniform_log (ha : a.Valid) (hθ : 0 < θ) (hc : 0 < c) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d in 𝓝 (0:ℂ), 0 < ‖d‖ → |d.arg| ≤ π - θ →
    ∀ (u : State) (T x : ℝ) (p : LogPair u T), Regular p →
      (∀ i, c ≤ ‖u i‖^2 ∧ ‖u i‖^2 ≤ B) → 2*c*T ≤ 1 → x = inv a T →
      productTime a (time a x d) ∈ slit T ∧
      ∀ i, ‖error a x d (p.ell i (productTime a (time a x d)))‖ ≤ K * cube ‖d‖ := by
  let b₀ := c^2/B^3
  have hb : 0 < b₀ := by unfold b₀; positivity
  have hC : 0 < 2*a.M/c/b₀ := by have h := ha.M_pos; positivity
  obtain ⟨L,hL,hc'⟩ := uniform_correction hC
  obtain ⟨k,hk,hu⟩ := unit_bounds a hθ
  refine ⟨L+k,add_pos hL hk,?_⟩
  filter_upwards [hc',hu,Metric.closedBall_mem_nhds (0:ℂ) zero_lt_one] with
    d hcor hd' hr hd hg u T x p hp hU hT hx
  rw [Metric.mem_closedBall,dist_zero_right] at hr
  obtain ⟨hm,he⟩ := time_log ha p.pos hx (norm_pos_iff.mp hd) hd'.1 hg hd'.2.1
  refine ⟨hm,?_⟩
  intro i
  let v := productTime a (time a x d)
  have hall : ‖p.ell i v - Slit.ell 6 T v‖ ≤ L * cube ‖d‖ := by
    rcases (hp c B hc hB hU i).2 with hl|⟨b,hb',j,hj⟩
    · rw [hl,sub_self,norm_zero]
      exact mul_nonneg hL.le (cube_nonneg (norm_nonneg _))
    rw [hj]
    exact hcor b T (hb.trans_le hb') v hm
      (ratio_bound ha p.pos hx hc hb hT hb' hd'.2.2.1) j
  have he' : error a x d (p.ell i v) =
      p.ell i v - Slit.ell 6 T v - Complex.log (step a d) := by
    unfold error v
    rw [he]
    ring
  rw [he',add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hall (hd'.2.2.2.trans
    (mul_le_mul_of_nonneg_left (le_cube hd hr) hk.le)))

end Sector
end DelayedHopf
