module

public import HopfSolutions.Proof.SweepBounds
public import HopfSolutions.Proof.DependOperator

/-! Uniform bounds for all coefficients at fixed degree on the displacement disk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Tracks Cells Passage Spectral Modulated
variable {a : Data} {b : Setup} {η r s c A B C D R L χ χ₀ K κ ρ Y w x y M : ℝ}
variable {X : Space} {i : Channel} {j : Side} {n : ℤ} {m k d : ℕ} {z t e ξ : ℂ}
variable {U V G H : ℂ → Jet} {F : Trace} {F₀ : Frame} {J : Jet} {S : Set ℂ}
variable {P : DiskFlow.Pair} {u : Trajectory} {A₀ : Waves} {W : Space → Factors} {v : Quad}

lemma uniform_size (ha : a.Valid) (he : 0 < η) (hn : 0 < N a η)
    (χ : ℝ) (X : Space) (m : ℕ) (x y : ℝ) :
    ∃ c K, ∀ ξ, ‖ξ‖ ≤ a.σ/4 → ‖delta a η X ξ‖ ≤ 1 → Size a x y (param a η χ X ξ m) c K := by
  obtain ⟨c,B,q⟩ := Tracks.sized ha he hn χ X m x y
  let b (i : Channel) (d : ℕ) := ‖velocity a i 0*(η:ℂ)‖*(a.μ*Initial.mass a.σ/(a.σ/4)^d)
  obtain ⟨D,_,hg⟩ := finite_bound b m
  let K := max D (B+B)
  have hB := q.pos
  have hk : B ≤ K := le_max_of_le_right (le_add_of_nonneg_right (by positivity))
  refine ⟨c,K,fun ξ hz he => ⟨ha,q.damp,hB.trans_le hk,q.re,fun i n => (q.heat i n).trans
    (mul_le_mul_of_nonneg_right hk (sq_nonneg _)),?_,fun i n => (q.time i n).trans hk,
    fun i n d hd => (q.first i n d hd).trans (mul_le_mul_of_nonneg_right hk (freq_pos _).le),
    fun i n d hd => (q.second i n d hd).trans hk,fun i n => (q.cub i n).trans hk,
    ?_⟩⟩
  case refine_2 =>
    intro i d hd
    apply le_trans _ ((hg i d hd).trans (le_max_left ..))
    simp only [param,norm_mul,b]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (le_div_iff₀ (by have := ha.σ_pos; positivity)).mpr (supply_bound ha hz X i d)
  intro t ht i n
  have h : (param a η χ X ξ m).diag t i n = (params a η χ X m).diag t i n +
      (params a η χ X m).time i n * delta a η X ξ := by
    simp only [param,Coeff.diag]; ring
  rw [h]
  apply (norm_add_le ..).trans
  rw [norm_mul]
  exact le_max_of_le_right (add_le_add (q.diag t ht i n)
    ((mul_le_of_le_one_right (norm_nonneg _) he).trans (q.time i n)))

lemma hol_load (ha : a.Valid) (ho : IsOpen S) (B : ℝ)
    (hz : ∀ z ∈ S, ‖z‖ < a.σ/4) (hd : DifferentiableOn ℂ (delta a η X) S)
    (hu : Dependence.Hol S U) (hb : ∀ z ∈ S, Bound (U z) B) (m : ℕ) (χ : ℝ) (t : ℂ) :
    Dependence.Hol S (fun z => (param a η χ X z m).load t (U z)) := by
  have hc := hu.tracks ho hb
  intro i n d
  have he : DifferentiableOn ℂ (fun z => (param a η χ X z m).diag t i n) S := by
    simp_rw [diag_eq]
    exact (hd.const_add t).const_mul _ |>.const_add _
  have hs : DifferentiableOn ℂ (fun z => if n = 0 then (param a η χ X z m).feed i d else 0) S := by
    split_ifs
    · exact (show DifferentiableOn ℂ (fun z => supply a X z i d) S from
        fun z h => (supply_an ha (hz z h) X i d).differentiableAt.differentiableWithinAt).const_mul _
    exact differentiableOn_const _
  by_cases h : d ≤ m
  · have hm (z) : (param a η χ X z m).m = m := rfl
    simp only [Coeff.load,hm,truncate,ite_eq_left h]
    exact ((((he.mul (hu i n d)).add ((hu i n (d+1)).const_mul _)).add
      ((hu i n (d+2)).const_mul _)).add ((hc i n d).const_mul _)).add hs
  have hm (z) : (param a η χ X z m).m = m := rfl
  simp only [Coeff.load,hm,truncate,ite_eq_right h]
  exact differentiableOn_const _

end Sweep
end DelayedHopf
