module

public import HopfSolutions.Proof.SweepRun

/-! Initial error and size in the full frequency moment for the displaced problem. -/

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
lemma initial_error (q : Section.Record a η χ x Y w R K u A₀ F P)
    (ha : a.Valid) (hn : 0 < N a η) (hh : Late.normal a η)
    (he : η ∈ Ioc 0 1) (hr : r ∈ Ioc 0 a.σ) (hR : 2*r ≤ R) (hk : 0 < K)
    (hχ : |χ| ≤ χ₀) (hξ : ‖ξ‖ ≤ r/8) (hδ : ‖delta a η X ξ‖ ≤ w/2)
    (hc : Run a η χ X ξ m x y D L F U V) (hy : a.p*(y-x) ≤ Y)
    (hz : z ∈ wall a x y) (hs : s ∈ Icc 0 (r/32)) :
    JetBound m s (8/η * initialError a η χ₀ K (K*Initial.mass r) r m)
      (defect a (param a η χ X ξ m) U V z) := by
  have ht := strip_add q.extension.1 (Section.wall_strip (half_pos q.extension.1) hy hz) hδ
  have hp (t) (ht : t ∈ strip x Y w) : Envelope a η (2*r) K (F t) := by
    have hu := mul_le_of_le_one_left hk.le
      (show Real.sqrt η ≤ 1 by simpa using Real.sqrt_le_sqrt he.2)
    exact ⟨hk.le,fun j => ((record_env q hk hR ht).point j).trans
      (mul_le_mul_of_nonneg_right hu (E_pos ..).le)⟩
  rw [show 8/η * initialError a η χ₀ K (K*Initial.mass r) r m =
    4*(2/η * initialError a η χ₀ K (K*Initial.mass r) r m) by ring]
  apply halve_radius hs.1 (s := r/16) (by linarith [hs.2]) (hc.short hz.1)
  intro i d hd
  have h₀ := hr.1
  have hη := he.1
  apply (Modulated.mismatch_bound (X := X) ha hn hh he hr hχ hξ (hp _ ht)
    (hp _ (Section.strip_conj ht)) hd i).mult (by positivity) (by positivity)
  intro n
  rw [line,hc.initial hz hη hd,line,Modulated.difference,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,
    Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    norm_mul,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hη.le]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    ((Passage.velocity_slope ha i n).bound ha) hη.le) (norm_nonneg _)

lemma start_size (q : Section.Record a η χ x Y w R K u A₀ F P) (hz : z ∈ strip x Y (w/2))
    (hr : 0 < r) (hR : 2*r ≤ R) (hk : 0 < K) (hn : 0 < N a η)
    (hξ : ‖ξ‖ ≤ r) (hδ : ‖delta a η X ξ‖ ≤ w/2) (hs : s ∈ Icc 0 (r/4)) (m : ℕ) :
    JetBound m s (4*(Real.sqrt η*K*momentSum r)) (start a η X ξ m F z) := by
  have ht := strip_add q.extension.1 hz hδ
  apply halve_radius (J := start a η X ξ m F z) hs.1 (s := r/2) (by linarith [hs.2]) (short_trunc m _)
  intro i d hd
  have hs' : r/2 ∈ Icc 0 (r/2) := ⟨(half_pos hr).le,le_rfl⟩
  unfold start
  cases i
  · rw [seed_direct hd]
    exact (twist_env (record_env q hk hR ht) hξ).lift hn hr hs' X d
  rw [seed_other hn hd,← mirror_twist hn,mirror_lift]
  exact mirror_est ((twist_env (record_env q hk hR (Section.strip_conj ht))
    (z := conj ξ) (by simpa)).lift hn hr hs' X d)

end Sweep
end DelayedHopf
