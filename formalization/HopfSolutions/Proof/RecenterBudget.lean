module

public import HopfSolutions.Proof.RecenterPolynomial
public import HopfSolutions.Proof.FastCubic

/-! Spatial and tangent bounds in the angular moment norm. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Recenter

open Tracks Spectral Passage Growth Dependence
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

lemma dy_budget (hr : 0 < r) (hp : Fast.Budget m r A P) :
    Fast.Budget m r (m/r*A) (dy P) := by
  refine ⟨dy_short hp.cut,Fast.scale_control hp.bound (by positivity) ?_⟩
  intro i n
  rw [dy,mul_left_comm ((m:ℝ)/r)]
  apply mul_le_mul_of_nonneg_left _ (freq_pos n).le
  rw [div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm,
    gradient_id (hp.cut i n _ (Nat.lt_succ_self _))]
  exact moment_le hr.le ..

lemma tangent_bound (hr : 0 < r) (hp : Fast.Budget m r A P) (hq : Fast.Budget m r B Q) :
    Control m r freq (tangent P Q) (3*A^2*B) := by
  have h := Fast.add_control hr.le freq_one
    (Fast.add_control hr.le freq_one (Fast.triple_est hr hq hp hp) (Fast.triple_est hr hp hq hp))
    (Fast.triple_est hr hp hp hq)
  exact fun i => (h i).le (le_of_eq (by ring))

def rim (m : ℕ) (J : Jet) : Jet := fun i n d => if d = m then J i n d else 0

lemma rim_norm (m : ℕ) (r : ℝ) (J : Jet) (i n) :
    pnorm m r (rim m J i n) = ‖J i n m‖*r^m := by
  rw [pnorm,Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · simp [rim]
  intro d _ hd
  simp [rim,hd]

lemma rim_bound (hr : 0 ≤ r) (h : Control m r freq J A) :
    Fast.Budget m (r/2) ((1/2:ℝ)^m*A) (rim m J) := by
  refine ⟨fun i n d hd => by simp [rim,ne_of_gt hd],fun i T => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i T) (by positivity : 0 ≤ (1/2:ℝ)^m))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  change freq n * pnorm m (r/2) (rim m J i n) ≤ _ * (freq n * pnorm m r (J i n))
  rw [rim_norm,mul_left_comm ((1/2:ℝ)^m)]
  apply mul_le_mul_of_nonneg_left _ (freq_pos n).le
  rw [show r/2=r*(1/2) by ring,mul_pow,← mul_assoc,mul_comm]
  exact mul_le_mul_of_nonneg_left (pnorm_point hr le_rfl _) (by positivity)

lemma edge_cubic (hr : 0 < r) (hp : Fast.Budget m r A P) :
    Fast.Budget m (r/2) ((1/2:ℝ)^m*(3*A^2*(m/r*A))) (edge m (cubic P)) := by
  change Fast.Budget _ _ _ (rim m (dy (cubic P)))
  rw [dy_cubic (hp.lines hr)]
  exact rim_bound hr.le (tangent_bound hr hp (dy_budget hr hp))

end Recenter
end DelayedHopf
