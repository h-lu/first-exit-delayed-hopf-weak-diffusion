module

public import HopfSolutions.Proof.PicardStep

/-! From bounded iteration to a fixed point on the closed contour domain, including uniform convergence of each mode. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Iteration


open Contour
variable {a : Data} {b e η K M D : ℝ} {w : ℤ → ℝ} {β : ℂ} {u v : Trace}

def Fixed (S : Set ℂ) (a : Data) (η : ℝ) (β : ℂ) (u : Trace) :=
  EqOn (picard a η β u) u S

def approx (a : Data) (η : ℝ) (β : ℂ) (u : Trace) (n : ℕ) :=
  (picard a η β)^[n] u

lemma succ (a : Data) (η : ℝ) (β : ℂ) (u : Trace) (n : ℕ) :
    approx a η β u (n+1) = picard a η β (approx a η β u n) :=
  Function.iterate_succ_apply' ..

def remainder (M : ℝ) (n : ℕ) := 4*M*(1/2:ℝ)^n

lemma rem_nonneg (h : 0 ≤ M) (n : ℕ) : 0 ≤ remainder M n := by
  unfold remainder
  positivity

lemma rem_zero (M : ℝ) : Tendsto (remainder M) atTop (𝓝 0) := by
  unfold remainder
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).const_mul (4*M)

lemma uniform_near (ha : a.Valid) (h : Domain a η b e β w K M)
    {f : ℕ → Trace} {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ n, 0 ≤ d n)
    (hn : ∀ n, Near (wedge a b e) a η (rate M K) w (d n) (f n) v) (j : ℤ) :
    TendstoUniformlyOn (fun n z => f n z j) (fun z => v z j) atTop (wedge a b e) := by
  have ht : Tendsto (fun n => d n*timeMax a η (rate M K)*w j) atTop (𝓝 0) := by
    simpa using (hd.mul_const (timeMax a η (rate M K))).mul_const (w j)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n h₁ z hz
  rw [dist_comm,dist_eq_norm]
  exact ((hn n z hz j).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (time_range ha h.apex h.eta (rate_pos M K) hz).2
      (hp n)) (h.weight.pos j).le)).trans_lt h₁

lemma limit_near (ha : a.Valid) (h : Domain a η b e β w K M)
    (hf : ∀ n, Controlled (wedge a b e) w M (approx a η β u n)) :
    ∃ v, ∀ n, Near (wedge a b e) a η (rate M K) w (remainder M n)
      (approx a η β u n) v := by
  let f := approx a η β u
  let S := wedge a b e
  let W := timeWeight a η (rate M K)
  have hm := h.bound
  have hi (n : ℕ) : Near S a η (rate M K) w (2*M*(1/2:ℝ)^n) (f n) (f (n+1)) := by
    induction n with
    | zero =>
      rw [pow_zero,mul_one]
      exact h.close ha (hf _).2 (hf _).2
    | succ n ih =>
      rw [show 2*M*(1/2:ℝ)^(n+1) = 2*M*(1/2:ℝ)^n/2 by rw [pow_succ]; ring]
      have hu := h.step ha (hf _) (hf _) (by positivity) ih
      rw [← succ,← succ] at hu
      exact hu
  have ht (z : ℂ) (hz : z ∈ S) (j : ℤ) (n : ℕ) :
      dist (f n z j) (f (n+1) z j) ≤ 2*M*W z*w j * (1/2:ℝ)^n := by
    rw [dist_eq_norm]
    exact (hi n z hz j).trans_eq (by unfold W; ring)
  have hl (z : ℂ) (j : ℤ) : ∃ y : ℂ, z ∈ S → Tendsto (fun n => f n z j) atTop (𝓝 y) := by
    by_cases hz : z ∈ S
    · obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric
        (f := fun n => f n z j) _ _ one_half_lt_one (ht z hz j))
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun hh => (hz hh).elim⟩
  choose v hv using hl
  refine ⟨v,fun n z hz j => ?_⟩
  rw [← dist_eq_norm]
  have hh := dist_le_of_le_geometric_of_tendsto _ _ one_half_lt_one (ht z hz j)
    (hv z j hz) n
  exact hh.trans_eq (by unfold remainder W; ring)


lemma bounded_limit (ha : a.Valid) (h : Domain a η b e β w K M)
    (hf : ∀ n, Controlled (wedge a b e) w M (approx a η β u n)) :
    ∃ v, Controlled (wedge a b e) w M v ∧ Fixed (wedge a b e) a η β v ∧
      ∀ z ∈ wedge a b e, ∀ j, Tendsto (fun n => approx a η β u n z j) atTop (𝓝 (v z j)) := by
  obtain ⟨v,hv⟩ := limit_near ha h hf
  have hu := uniform_near ha h (rem_zero M) (rem_nonneg h.bound) hv
  have ht (z : ℂ) (hz : z ∈ wedge a b e) (j : ℤ) :
      Tendsto (fun n => approx a η β u n z j) atTop (𝓝 (v z j)) :=
    (hu j).tendsto_at hz
  have hc : Controlled (wedge a b e) w M v := by
    refine ⟨fun j => Approximable.limit (hu j) (Eventually.of_forall fun n => (hf n).1 j),
      fun z hz j => ?_⟩
    exact le_of_tendsto (ht z hz j).norm (Eventually.of_forall fun n => (hf n).2 z hz j)
  refine ⟨v,hc,fun z hz => ?_,ht⟩
  ext1 j
  have h₁ : Tendsto (fun n => remainder M n/2) atTop (𝓝 0) := by
    simpa using (rem_zero M).div_const 2
  have h₂ (n : ℕ) := h.step ha (hf n) hc (rem_nonneg h.bound n) (hv n)
  have h₃ := (uniform_near ha h h₁ (fun n => div_nonneg (rem_nonneg h.bound n) zero_le_two)
    (f := fun n => picard a η β (approx a η β u n)) h₂ j).tendsto_at hz
  have h₄ := (ht z hz j).comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def,succ] at h₄
  exact tendsto_nhds_unique h₃ h₄

end Iteration
end DelayedHopf
