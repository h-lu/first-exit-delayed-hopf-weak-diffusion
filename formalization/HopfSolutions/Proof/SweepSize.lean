module

public import HopfSolutions.Proof.SweepAlgebra

/-! Parameter bounds and uniqueness under simultaneous reflection of time and center. -/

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
lemma sized (ha : a.Valid) (he : 0 < η) (hn : 0 < N a η)
    (χ : ℝ) (X : Space) (ξ : ℂ) (m : ℕ) (x y : ℝ) :
    ∃ c K, Size a x y (param a η χ X ξ m) c K := by
  obtain ⟨c,B,q⟩ := Tracks.sized ha he hn χ X m x y
  obtain ⟨D,hD,hg⟩ := finite_bound (fun i d => ‖(param a η χ X ξ m).feed i d‖) m
  let K := max D (B+B*‖delta a η X ξ‖)
  have hB := q.pos
  have hk : B ≤ K := le_max_of_le_right (le_add_of_nonneg_right (by positivity))
  refine ⟨c,K,ha,q.damp,hB.trans_le hk,q.re,fun i n => (q.heat i n).trans
    (mul_le_mul_of_nonneg_right hk (sq_nonneg _)),?_,fun i n => (q.time i n).trans hk,
    fun i n d hd => (q.first i n d hd).trans (mul_le_mul_of_nonneg_right hk (freq_pos _).le),
    fun i n d hd => (q.second i n d hd).trans hk,fun i n => (q.cub i n).trans hk,
    fun i d hd => (hg i d hd).trans (le_max_left ..)⟩
  intro t ht i n
  have h : (param a η χ X ξ m).diag t i n = (params a η χ X m).diag t i n +
      (params a η χ X m).time i n * delta a η X ξ := by
    simp only [param,Coeff.diag]; ring
  rw [h]
  apply (norm_add_le ..).trans
  rw [norm_mul]
  exact le_max_of_le_right (add_le_add (q.diag t ht i n)
    (mul_le_mul_of_nonneg_right (q.time i n) (norm_nonneg _)))

lemma reflection (hu : Exact a x y s (param a η χ X (conj ξ) m) (start a η X (conj ξ) m F) U) :
    Exact a x y s (param a η χ X ξ m) (start a η X ξ m F) (reflect U) := by
  intro z hz
  let b := param a η χ X ξ m
  let E := start a η X ξ m F
  let E' := start a η X (conj ξ) m F
  let b' := param a η χ X (conj ξ) m
  have he (w : ℂ) (i n d) : E w i n d = conj (E' (conj w) i.other (-n) d) :=
    congrFun (congrFun (congrFun (start_conj a η X ξ m F w) i) n) d
  funext i n d
  change conj (U (conj z) i.other (-n) d) =
    out x (velocity a i n) (b.heat i n) (fun w => E w i n d)
      (fun w => b.load w (reflect U w) i n d) z
  rw [show (fun w => E w i n d) = (fun w => conj (E' (conj w) i.other (-n) d))
    from funext fun w => he w i n d]
  have hl (w : ℂ) : b.load w (reflect U w) i n d =
      conj (b'.load (conj w) (U (conj w)) i.other (-n) d) := by
    unfold reflect b b'
    rw [Sweep.load_conj]; rfl
  simp_rw [hl]
  rw [velocity_conj a i n,show b.heat i n = _ from heat_conj a η χ X m i n,
    hu (slab_mirror hz)]
  exact (out_conj (velocity a i.other (-n)) (b'.heat i.other (-n)) z x
    (fun w => b'.load w (U w) i.other (-n) d) (fun w => E' w i.other (-n) d)).symm

end Sweep
end DelayedHopf
