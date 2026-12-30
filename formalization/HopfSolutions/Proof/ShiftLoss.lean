module

public import HopfSolutions.Proof.ShiftProjection

/-! Angular moment needed by the first and second derivative commutators. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Shift

open Tracks Spectral Passage Growth Dependence Recenter
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

variable {Y Z : ℝ → Jet} {T : ℝ} {π₀ : Channel → ℤ → ℂ}

lemma edge_bound (hr : 0 < r) (hd : d ≤ m) (hp : Fast.Budget m r A P) :
    Fast.Budget d (r/2) ((1/2:ℝ)^d*(m/r*A)) (edge d P) :=
  rim_bound hr.le (Fast.narrow_control hd ⟨hr.le,le_rfl⟩ (dy_budget hr hp).bound)

lemma edge_twice (hr : 0 < r) (hd : d ≤ m) (hp : Fast.Budget m r 1 P) :
    Fast.Budget d (r/2) ((1/2:ℝ)^d*(3*(m/r)^2)) (edge d (dy P)+dy (edge d P)) := by
  have h₀ := edge_bound hr hd hp
  have h₁ := edge_bound hr hd (dy_budget hr hp)
  have h₂ := dy_budget (half_pos hr) h₀
  apply (h₁.add (half_pos hr).le h₂).le
  have hh : (d:ℝ)/(r/2) ≤ (m:ℝ)/(r/2) := by gcongr
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh (by positivity))).trans_eq ?_
  ring

lemma diffusion_le (ha : a.Valid) (i : Channel) (he : η ∈ Ioc 0 1) :
    ‖diffusion a η i‖ ≤ unitCost a := by
  rw [diffusion_norm ha he.1]
  have := ha.D_pos
  apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀ he.1.le he.2)).trans
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

lemma dx_le (h : Room a b η) (i n) :
    ‖Growth.dx a η i n‖ ≤ unitCost a * freq n := by
  apply (dx_bound h.valid h.ep h.pos h.normal i n).trans
  have hu := unit_pos h.valid
  exact mul_le_mul (mul_le_of_le_one_right hu.le h.small.2)
    (le_add_of_nonneg_left zero_le_one) (abs_nonneg _) hu.le

lemma lost_bound (h : Room a b η) (hd : d ≤ m) (hp : Fast.Budget m η 1 P) :
    Mass d (η/2)
      (unitCost a*((1/2:ℝ)^d*(m/η)) + unitCost a*((1/2:ℝ)^d*(3*(m/η)^2)))
      (lost a η d P) := by
  have hu := (unit_pos h.valid).le
  have hr := (half_pos h.ep).le
  have hf := weighted hr (edge_bound h.ep hd hp) hu (dx_le h)
  simp only [mul_one] at hf
  exact hf.add hr (mass hr (multiply hr (edge_twice h.ep hd hp) hu
    (fun i _ => diffusion_le h.valid i h.small)))

def penalty (a : Data) (b : Setup) (K : ℝ) :=
  b.Cstar+1 + K*(unitCost a*(b.Cstar+1) + unitCost a*(3*(b.Cstar+1)^2))

def tail (a : Data) (b : Setup) (η K : ℝ) :=
  (1/2:ℝ)^(smallDegree η)*(penalty a b K / η^4)

lemma penalty_pos (ha : a.Valid) (hb : 1 < b.Cstar) (hk : 0 ≤ K) : 0 < penalty a b K := by
  have := unit_pos ha
  unfold penalty
  positivity

lemma projection_error (h : Room a b η) (hd : smallDegree η ≤ bigDegree b η)
    (hp : Fast.Budget (bigDegree b η) η 1 P) (hc : ‖c‖ ≤ K) :
    Mass (smallDegree η) (η/2) (tail a b η K)
      (edge (smallDegree η) P + c • lost a η (smallDegree η) P) := by
  have hr := (half_pos h.ep).le
  have h₁ := mass hr (edge_bound h.ep hd hp)
  have h₂ := (lost_bound h hd hp).smul c
  have hk := (norm_nonneg _).trans hc
  have hu := unit_pos h.valid
  have he := h.ep
  have hb := h.Cgt
  have hm : (bigDegree b η:ℝ)/η ≤ (b.Cstar+1)/η^2 := by
    rw [div_le_div_iff₀ he (sq_pos_of_pos he)]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (degree_upper hb he h.small.2) he.le)
  have hh : (bigDegree b η:ℝ)/η ≤ (b.Cstar+1)/η^4 :=
    hm.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos he _)
      (pow_le_pow_of_le_one he.le h.small.2 (by norm_num)))
  apply (h₁.add hr h₂).le
  simp only [mul_one]
  calc
    _ ≤ (1/2:ℝ)^(smallDegree η)*((b.Cstar+1)/η^4) +
        K * (unitCost a*((1/2:ℝ)^(smallDegree η)*((b.Cstar+1)/η^4)) +
          unitCost a*((1/2:ℝ)^(smallDegree η)*(3*((b.Cstar+1)/η^2)^2))) := by gcongr
    _ = _ := by unfold tail penalty; ring

end Shift
end DelayedHopf
