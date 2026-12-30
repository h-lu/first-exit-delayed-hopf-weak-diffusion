module

public import HopfSolutions.Proof.RebuildSplit

/-! A single tolerance for the true initial data and the physical balance. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Rebuild

open Growth Tracks Passage Spectral Wiener Cells

variable {a : Data} {b : Setup} {η χ r R Z x y t s A B C D K : ℝ}
variable {m d k : ℕ} {i : Channel} {n j : ℤ} {X : Space} {P Q : ℕ → ℂ}
variable {p q : ℤ → ℂ} {u v : Jet} {J W : ℂ → Jet} {z w : ℂ}
variable {N₀ : ℤ} {F G H : ℕ → ℤ → ℂ}
variable {c : Coeff} {χ₀ : ℝ} {T : Frame} {G₀ : Trace}
variable {w₀ Y H₀ L₀ : ℝ} {u₀ : Trajectory} {A₀ : Waves} {P₀ : DiskFlow.Pair}

structure Precision (a : Data) (b : Setup) (η χ₀ B R K : ℝ) : Prop where
  zone : b.Rstar*η/2 ≤ min R a.σ/4
  input : K*Cells.alg*(1/2)^bigDegree b η ≤ Real.exp (-B/η)
  output : cost a χ₀*(1/2)^bigDegree b η + η*Real.exp (-B/η) ≤ Real.exp (-B/η)

lemma precision (ha : a.Valid) (hc : degreeFloor B ≤ b.Cstar)
    (hr : 0 < R) (hk : 0 < K) (hχ : 0 < χ₀) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Precision a b η χ₀ B R K := by
  have hh : Tendsto (fun η : ℝ => b.Rstar*η/2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (eta_tendsto.const_mul b.Rstar).div_const 2
  have hm := lt_min hr ha.σ_pos
  have h₁ := Cells.alg_pos
  have h₂ : 0 < cost a χ₀ := by
    unfold cost
    have := Initial.mass_pos ha.σ_pos
    have := ha.μ_pos
    positivity
  filter_upwards [hh.eventually (ge_mem_nhds (by positivity : 0 < min R a.σ/4)),
    Spectral.absorb (K*Cells.alg) B 0,Spectral.absorb (2*cost a χ₀) B 0,eta_small,
    eta_tendsto.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with η hZ hi ho he ht
  simp only [pow_zero,div_one] at hi ho
  have hp := degree_error hc he.1
  refine ⟨hZ,(mul_le_mul_of_nonneg_left hp (mul_pos hk h₁).le).trans hi,?_⟩
  linarith only [ho,mul_le_mul_of_nonneg_left hp h₂.le,
    mul_le_mul_of_nonneg_right ht (Real.exp_pos (-B/η)).le]

abbrev interp (a : Data) (b : Setup) (η : ℝ) (X : Space) (J : ℂ → Jet) (s Z : ℝ) :=
  value (bigDegree b η) (N a η) X Z (line (J (clock a η s)) .direct)

variable (h : Slice a b η χ χ₀ B X T G₀ J W T.right)
include h

lemma rec_sum (hs : s ∈ Icc (slow a η T.left) (slow a η T.right)) (Z) :
    HasSum (reconstructedMode a b η X J s Z) (interp a b η X J s Z) := by
  have ht := clock_maps a h.room.ep T.left T.right hs
  have hl := h.sol.solution.good.lines (axis h.room.valid ht)
  exact item_sum (m := bigDegree b η) (fun d _ => hl .direct d) _ _ _

lemma input (ho : T.left ≤ T.right) (hy : a.p*(T.right-T.left) ≤ Y)
    (q : Section.Record a η χ T.left Y w₀ R K u₀ A₀ G₀ P₀)
    (hr : 0 < R) (hk : 0 < K) (hp : Precision a b η χ₀ B R K) (hz : |Z| ≤ b.Rstar*η/2) :
    ‖interp a b η X J (slow a η T.left) Z -
      u₀ (slow a η T.left) (X+(Z:Space))‖ ≤ Real.exp (-B/η) := by
  have hl : (T.left:ℂ) ∈ wall a T.left T.right :=
    ⟨axis h.room.valid (left_mem_Icc.mpr ho),rfl⟩
  have hs := Section.wall_strip q.extension.1 hy hl
  have hf := (Spectral.point q hs h.room.small ⟨hr,le_rfl⟩ hk X).1
  have hm := hf.summed h.room.pos hr
  have hc := q.extension.2.2 T.left (by simpa using q.extension.1)
  have ht := DelayedHopf.synth_point hm (X+(Z:Space))
  rw [← synth_recover (funext hc.2).symm hm] at ht
  have hZ : |Z| ≤ R/4 := hz.trans (hp.zone.trans
    (div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)))
  unfold interp
  rw [clock_slow a h.room.ep,h.sol.solution.start hl,value_eq
    (fun _ hd => entry_direct hd)]
  exact (initial_error h.room.pos hr hZ hf ht _).trans hp.input

end Rebuild
end DelayedHopf
