module

public import HopfSolutions.Proof.RecenterRadius
public import HopfSolutions.Proof.ModSupply

/-! Top-degree estimates from one extra coefficient of the datum or the forcing. -/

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

open Modulated

lemma extra (hr : 0 < r) (hp : Fast.Budget (m+1) r A (truncate (m+1) P)) :
    Fast.Budget m (r/2) ((1/2:ℝ)^m * (((m:ℝ)+1)/r*A)) (edge m P) := by
  have h : edge m P = rim m (dy (truncate (m+1) P)) := by
    funext i n d
    by_cases hd : d = m <;> simp [edge,rim,hd,dy,gradient,truncate]
  rw [h,← Nat.cast_succ]
  apply rim_bound hr.le
  exact Fast.narrow_control (Nat.le_succ m) ⟨hr.le,le_rfl⟩ (dy_budget hr hp).bound

def input (a : Data) (η : ℝ) (X : Space) (ξ : ℂ) : Jet :=
  fun i n d => if n = 0 then velocity a i 0 * η * supply a X ξ i d else 0

lemma input_control (ha : a.Valid) (he : 0 < η) (hξ : ‖ξ‖ ≤ a.σ/4)
    (hr : r ∈ Icc 0 (a.σ/8)) (X m) :
    Control m r freq (input a η X ξ) (2*η*Fast.forcingCost a) := by
  intro i S
  have hn (n : ℤ) (h : n ≠ 0) : freq n * pnorm m r (input a η X ξ i n) = 0 := by
    simp [input,h,pnorm]
  change ∑ n ∈ S, freq n * pnorm m r (input a η X ξ i n) ≤ _
  by_cases hz : (0:ℤ) ∈ S
  · rw [Finset.sum_eq_single_of_mem 0 hz (fun n _ hu => hn n hu)]
    have h : input a η X ξ i 0 = (velocity a i 0 * (η:ℂ)) • supply a X ξ i := by
      funext d; simp [input]
    rw [h,pnorm_scale,norm_mul,Complex.norm_real,Real.norm_of_nonneg he.le,
      show freq 0 = 1 by simp [freq],one_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ((velocity_slope ha i 0).bound ha) he.le)
      (supply_size ha hξ hr X i m) (pnorm_nn hr.1 _ _) (by positivity)
  rw [Finset.sum_eq_zero (fun n h => hn n (fun hn => hz (hn ▸ h)))]
  have := Fast.forcing_pos ha
  positivity

lemma supply_edge (ha : a.Valid) (he : 0 < η) (hξ : ‖ξ‖ ≤ a.σ/4)
    (hr : r ∈ Ioc 0 (a.σ/8)) (X m) :
    Fast.Budget m (r/2) ((1/2:ℝ)^m * (((m:ℝ)+1)/r*(2*η*Fast.forcingCost a)))
      (rim m (supplyD a η X ξ)) := by
  have h : supplyD a η X ξ = dy (input a η X ξ) := by
    funext i n d
    by_cases hn : n = 0 <;> simp [input,hn,dy,gradient,supplyD]
    ring
  rw [h]
  exact extra hr.1 (Fast.cut_control hr.1.le (input_control ha he hξ ⟨hr.1.le,hr.2⟩ X (m+1)))


lemma multiply (hr : 0 ≤ r) (hp : Fast.Budget m r A P) {q : Channel → ℤ → ℂ}
    (hk : 0 ≤ K) (hq : ∀ i n, ‖q i n‖ ≤ K) :
    Fast.Budget m r (K*A) (fun i n => q i n • P i n) := by
  refine ⟨fun i n d hd => by simp [hp.cut i n d hd],Fast.scale_control hp.bound hk ?_⟩
  intro i n
  rw [pnorm_scale,mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hq i n) (pnorm_nn hr _ _))
    (freq_pos n).le

lemma top_bound (ha : a.Valid) (he : 0 < η) (hξ : ‖ξ‖ ≤ a.σ/4) (hχ : |χ| ≤ χ₀)
    (hr : r ∈ Ioc 0 (a.σ/8)) (hp : Fast.Budget m r 1 P) (X) :
    Fast.Budget m (r/2)
      ((4*(1+χ₀))/η * ((1/2:ℝ)^m*(3*(m/r))) +
        (1/2:ℝ)^m * (((m:ℝ)+1)/r*(2*η*Fast.forcingCost a))) (top a η χ X ξ m P) := by
  have hk := (abs_nonneg _).trans hχ
  have hh := multiply (half_pos hr.1).le (edge_cubic hr.1 hp)
    (by positivity) (cub_bound ha he hχ X m)
  simp only [one_pow,mul_one] at hh
  have h := hh.add (half_pos hr.1).le (supply_edge ha he hξ hr X m)
  convert h using 1
  funext i n d
  by_cases hd : d = m <;> simp [top,rim,hd,edge]

end Recenter
end DelayedHopf
