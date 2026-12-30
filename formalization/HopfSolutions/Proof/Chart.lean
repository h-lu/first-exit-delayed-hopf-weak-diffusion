module

public import HopfSolutions.Proof.ClusterUniform

/-! Quantitative disks with a single lower-bounded derivative throughout each disk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Geometry

open Packet

def size (n : ℕ) : ℝ := n+1
def tiny (n : ℕ) : ℝ := (size n)⁻¹

lemma size_pos (n : ℕ) : 0 < size n := by unfold size; positivity

lemma tiny_pos (n : ℕ) : 0 < tiny n := inv_pos.mpr (size_pos _)

lemma tiny_le (n : ℕ) : tiny n ≤ 1 :=
  inv_le_one_of_one_le₀ (by unfold size; linarith [Nat.cast_nonneg (α := ℝ) n])

lemma size_top : Tendsto size atTop atTop :=
  tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

lemma tiny_zero : Tendsto tiny atTop (𝓝 0) := size_top.inv_tendsto_atTop

def Chart (a : Data) (η x : ℝ) (n : ℕ) : Prop :=
  (∀ i, tiny n ≤ ‖Cwave a η i x‖) ∧
    ∃ j ∈ Icc 1 (n+1), ∃ G : ℂ → ℂ,
      AnalyticOnNhd ℂ G (Metric.ball (x:ℂ) (tiny n)) ∧
      (∀ z ∈ Metric.ball (x:ℂ) (tiny n), ‖G z‖ ≤ size n ∧ tiny n ≤ ‖iteratedDeriv j G z‖) ∧
      ∀ y : ℝ, |y-x| < tiny n → arrival a η y ≠ ⊤ ∧ G y = gap a η y

lemma near_zero {ι : Type*} {l : Filter ι} {z : ℂ} {x r : ι → ℝ}
    (hx : Tendsto (fun k => (x k:ℂ)) l (𝓝 z)) (hr : Tendsto r l (𝓝 0))
    {s : ℝ} (hs : 0 < s) :
    ∀ᶠ k in l, Metric.ball (x k:ℂ) (r k) ⊆ Metric.ball z s := by
  have ht := hr.add (tendsto_iff_dist_tendsto_zero.mp hx)
  rw [add_zero] at ht
  filter_upwards [ht.eventually_lt_const hs] with k hk
  intro w hw
  exact (dist_triangle w (x k:ℂ) z).trans_lt
    (lt_of_le_of_lt (add_le_add_left (Metric.mem_ball.mp hw).le _) hk)

variable {a : Data} {e : ℕ → ℝ} {ξ α t : ℝ}

lemma Cluster.input_bounds (h : Cluster a e ξ α t) (ha : a.Valid) {x : ℝ} {y : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 x)) (hz : regular a (wave a ξ α) x)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∀ᶠ k in atTop, ∀ i, tiny (n k) ≤ ‖Cwave a (e k) i (y k)‖ := by
  obtain ⟨hp,hq,_⟩ := by_real ha hz
  have ht := tiny_zero.comp hn
  have hu := (h.wave_lim ha (k := id) tendsto_id hy.ofReal).norm
  have hv := (h.wave_lim ha (k := id) tendsto_id hy.ofReal.neg).norm
  filter_upwards [h.small.eventually eta_small, ht.eventually_lt hu
    (by nlinarith [norm_nonneg (wave a ξ α x)]), ht.eventually_lt hv
      (by nlinarith [norm_nonneg (wave a ξ α (-x))])] with k he h1 h2 i
  cases i
  · rw [norm_plus ha he.1]; exact h1.le
  · rw [norm_minus ha he.1]; exact h2.le

lemma Cluster.charts (h : Cluster a e ξ α t) (ha : a.Valid) {x : ℝ} {y : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 x)) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hs : ∀ k, (y k : Space) ∈ sublevel a (e k) (3*tiny (n k))) :
    ∀ᶠ k in atTop, Chart a (e k) (y k) (n k) := by
  have ht := tiny_zero.comp hn
  have hr := ht.const_mul 3
  rw [mul_zero] at hr
  obtain ⟨hp,hm⟩ := h.limit_max ha hy hr hs
  have hh := at_max ha hp hm
  have hz := regular_real ha hh.1 hh.2
  obtain ⟨j,hj,hj'⟩ := nonflat_limit ha hz t
  have hu := (h.joint_deriv ha hz j).norm.eventually_const_lt (half_lt_self (norm_pos_iff.mpr hj'))
  have hv := (h.joint ha hz).2.norm.eventually_lt_const (lt_add_one _)
  let d := ‖iteratedDeriv j (patch a (wave a ξ α) t) x‖/2
  let B := ‖patch a (wave a ξ α) t x‖+1
  have hall : ∀ᶠ u : ℕ × ℂ in atTop ×ˢ 𝓝 (x:ℂ),
      regular a (series a (e u.1)) u.2 ∧
      ‖spatial a (e u.1) u.2‖ < B ∧ d < ‖iteratedDeriv j (spatial a (e u.1)) u.2‖ :=
    (h.joint ha hz).1.and (hv.and hu)
  obtain ⟨r,hR,hk⟩ := shrink (P := fun k z => regular a (series a (e k)) z ∧
    ‖spatial a (e k) z‖ < B ∧ d < ‖iteratedDeriv j (spatial a (e k)) z‖) hall
  have hd : 0 < d := half_pos (norm_pos_iff.mpr hj')
  filter_upwards [h.input_bounds ha hy hz hn,hn.eventually (eventually_ge_atTop j),
    ht.eventually_le_const hd,(size_top.comp hn).eventually (eventually_ge_atTop B),
    near_zero hy.ofReal ht hR,hk,h.small.eventually eta_small] with k h1 h2 h3 h4 h5 h6 h7
  refine ⟨h1,j,⟨hj,h2.trans (Nat.le_succ _)⟩,spatial a (e k),?_,?_,?_⟩
  · intro w hw
    exact regular_analytic (smooth a (e k)) (h6 w (h5 hw)).1 _
  · intro w hw
    have ha' := (h6 w (h5 hw)).2
    exact ⟨ha'.1.le.trans h4,h3.trans ha'.2.le⟩
  intro u hu
  have hU : (u:ℂ) ∈ Metric.ball (y k:ℂ) (tiny (n k)) := by
    rwa [Metric.mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact gap_eq ha h7.1 (h6 _ (h5 hU)).1

end Geometry
end DelayedHopf
