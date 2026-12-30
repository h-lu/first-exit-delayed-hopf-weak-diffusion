module

public import HopfSolutions.Proof.LogisticMaximum

/-! Uniform attainment and the pre-vertex bound in the first half of the peak window. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Logistic

variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p P ρ s t y z x r l M D w : ℝ}
variable {X : Space} {u : Trajectory} {e : Extraction} {d : ℕ} {V : Variations}

def Prior (a : Data) (b : Setup) (χ₀ : ℝ) :=
  ∃ K > (0:ℝ), Uniform a χ₀ fun η χ u => ∀ h : ℝ,
    IsGreatest (Set.range (profile a b η χ u .mixed h)) (top a b η χ u .mixed h) ∧
    ∀ X ∈ sublevel a η b.g₀, sc a η χ + η^3*h ≤ fromVertex a b η χ X 0 →
      profile a b η χ u .mixed h X ≤ K*η^(16/3:ℝ)

theorem prior (ha : a.Valid) (hs : SignalBounds a b χ₀ d) : Prior a b χ₀ := by
  obtain ⟨k,K,hk,hK,h⟩ := hs
  refine ⟨K^2,sq_pos_of_pos hK,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with η hh he χ hc u hu l
  have he' : 0 < η := he
  obtain ⟨hb,hm,hq,_⟩ := hh _ hc _ hu
  exact ⟨maximum ha he' hm (lt_of_lt_of_le (mul_pos hk (Real.rpow_pos_of_pos he' _)) hq) l,
    fun X hx => early ha he' hx (hb X hx).1⟩

lemma scale_pow (hh : 0 < h) :
    Tendsto (fun η : ℝ => η^h) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow hh.ne'] using
    ((Real.continuousAt_rpow_const 0 h (Or.inr hh.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))

lemma scale_mul (hh : 0 < h) (M : ℝ) :
    Tendsto (fun η : ℝ => M*η^h) (𝓝[>] 0) (𝓝 0) := by
  simpa using (scale_pow hh).const_mul M

lemma plateau_tendsto (a : Data) : Tendsto (plateau a) (𝓝[>] 0) (𝓝 a.p) := by
  have ht : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  unfold plateau
  simpa using (ht.const_mul a.B).const_add a.p

end Logistic
end DelayedHopf
