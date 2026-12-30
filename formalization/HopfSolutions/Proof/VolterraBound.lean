module

public import HopfSolutions.Proof.Volterra
public import HopfSolutions.Proof.ContourEstimates

/-! Testing the Volterra integral with separate source and packet envelopes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {b e η C : ℝ} {z : ℂ} {j : ℤ} {f : ℂ → ℂ}

namespace Route
variable (p : Route a b e (omega a η j) z)

lemma J_pair (ha : a.Valid) (hb : Apex a b) (he : -a.T ≤ e)
    (hf : Approximable (wedge a b e) f) :
    J a η j f z =
      piece z (along p.α) (reach z) (fun v => K a η j z v*f v) +
      piece p.w (along p.β) p.dist (fun v => K a η j z v*f v) := by
  have hi := J_step ha hb he hf (reach_nonneg z) (z := z) (d := along p.α) p.step η j
  have hh := J_step ha hb he hf (p.nonneg ha hb) (z := p.w) (d := along p.β) p.leg η j
  have hw : walk p.w (along p.β) p.dist = -(a.T:ℂ) := p.start
  rw [hw,J_zero,mul_zero,zero_add] at hh
  rw [hi,show walk z (along p.α) (reach z) = p.w by rfl,hh,← piece_mul,add_comm]
  simp only [← mul_assoc,K_join]

lemma J_norm (ha : a.Valid) (hb : Apex a b) (he : -a.T ≤ e)
    (hf : Approximable (wedge a b e) f) {g : ℂ → ℝ}
    (hg : Continuous g) (h : ∀ v ∈ wedge a b e, ‖f v‖ ≤ g v) :
    ‖J a η j f z‖ ≤ 2*p.test (fun v => weight a η (omega a η j) z v*g v) := by
  rw [p.J_pair ha hb he hf,test,mul_add]
  have hc := (weight_cont a η (omega a η j) z).mul hg
  have hi (v : ℂ) (hv : v ∈ wedge a b e) :
      ‖K a η j z v*f v‖ ≤ weight a η (omega a η j) z v*g v := by
    rw [norm_mul,K_norm ha]
    exact mul_le_mul_of_nonneg_left (h _ hv) (weight_pos ..).le
  have hα : |p.α| ≤ 1 := by rw [abs_of_nonneg p.tilt.lo]; exact p.tilt.hi.trans ha.q_lt_one.le
  have hβ : |p.β| ≤ 1 := p.slope.trans (by linarith [hb.slope,ha.p_lt_one])
  exact norm_add_le_of_le
    (piece_norm (d := along p.α) (z := z) (reach_nonneg z) hc (along_norm hα)
      (fun _ ht => hi _ (p.step _ ht)))
    (piece_norm (d := along p.β) (z := p.w) (p.nonneg ha hb) hc (along_norm hβ)
      (fun _ ht => hi _ (p.leg _ ht)))

lemma J_split (ha : a.Valid) (hb : Apex a b) (he : -a.T ≤ e)
    (hf : Approximable (wedge a b e) f) {u v : ℝ}
    (h : ∀ w ∈ wedge a b e, ‖f w‖ ≤ u+v*F a η b w) :
    ‖J a η j f z‖ ≤ 2*(u*p.plain η+v*p.charged η) := by
  apply (p.J_norm ha hb he hf (continuous_const.add
    (continuous_const.mul (F_cont a η b))) h).trans_eq
  let L := weight a η (omega a η j) z
  have hc : Continuous L := weight_cont ..
  have hh := F_cont a η b
  have hi : (fun w => L w*(u+v*F a η b w)) =
      (fun w => u*L w + v*(L w * F a η b w)) := by ext1 w; ring
  change 2 * p.test (fun w => L w*(u+v*F a η b w)) = _
  rw [hi,p.test_add (f := fun w => u*L w) (g := fun w => v*(L w*F a η b w))
    (continuous_const.mul hc) (continuous_const.mul (hc.mul hh)),
    p.test_mul,p.test_mul]
  rfl

end Route

lemma J_bound (ha : a.Valid) (hb : Apex a b) (he : -a.T ≤ e)
    (hp : Budgets a η b C) (hz : z ∈ wedge a b e)
    (hf : Approximable (wedge a b e) f) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ w ∈ wedge a b e, ‖f w‖ ≤ u*P a η j+v*F a η b w) :
    ‖J a η j f z‖ ≤ 2*(u*(C*η^2*packet a η b z j)+v*(C*η*F a η b z)) := by
  obtain ⟨p⟩ := route ha hb hz (omega a η j)
  refine (p.J_split ha hb he hf h).trans ?_
  rw [mul_assoc u]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hp.plain _ _ _ p) hu)
    (mul_le_mul_of_nonneg_left (hp.weighted _ _ _ p) hv)) zero_le_two

end Contour
end DelayedHopf
