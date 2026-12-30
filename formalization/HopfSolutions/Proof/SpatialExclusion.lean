module

public import HopfSolutions.Proof.SpatialHorizon

/-! Exclusion through the closed bulk horizon off the exceptional set. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spatial

open Peak
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {j n : ℤ} {d m : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : Space → ℝ} {S : Set Space}

lemma cap (ha : a.Valid) (hr : √a.p < ρ) :
    ∃ z ε : ℝ, 0 < z ∧ z < ρ ∧ 0 < ε ∧ ∀ B M : ℝ,
      ∀ᶠ η in 𝓝[>] (0:ℝ), B*√η ≤ z ∧ (plateau a η) ≤ 2 ∧ (plateau a η)+ε*2+M*η ≤ z^2 := by
  let z := (√a.p+ρ)/2
  have hz : √a.p < z := by unfold z; linarith
  have h₀ := Real.sqrt_pos.mpr ha.p_pos
  have h₁ : a.p < z^2 := by nlinarith only [hz,h₀,Real.sq_sqrt ha.p_pos.le]
  let ε := (z^2-a.p)/4
  refine ⟨z,ε,h₀.trans hz,by unfold z; linarith,by unfold ε; linarith,fun B M => ?_⟩
  have ht : Tendsto (fun η => B*√η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using eta_tendsto.sqrt.const_mul B
  have hh := ((Logistic.plateau_tendsto a).add_const (ε*2)).add (eta_tendsto.const_mul M)
  exact (ht.eventually_le_const (h₀.trans hz)).and
    (((Logistic.plateau_tendsto a).eventually_le_const (ha.p_lt_one.trans_le one_le_two)).and
      (hh.eventually_le_const (by unfold ε; linarith)))

theorem long (ha : a.Valid) (hb : b.Valid a h₁) (hh : 0 < h₁) (hl : ClockExists a)
    (ho : OrderWith a b χ₀ d J) (hp : Partition a b χ₀ h₁ J)
    (hw : History a b χ₀) (hr : √a.p < ρ) (hn : a.p ∉ exceptional) :
    Uniform a χ₀ fun η χ u => below a u ρ (sc a η χ+h₁*η^3) := by
  obtain ⟨z,ε,hz,hρ,hε,h⟩ := cap ha hr
  obtain ⟨B,_,h₀⟩ := hw
  obtain ⟨_,_,_,_,_,_,_,h₂⟩ := ho
  obtain ⟨_,_,_,_,hh'⟩ := hp
  obtain ⟨M,_,hm⟩ := hh' ε hε
  filter_upwards [eta_small,placement ha hb hl χ₀,h₀,h₂,hm,h B M] with
    η he h₃ h₄ h₅ h₆ h₇ χ hc u hu
  obtain ⟨_,_,_,_,_,_,hn'⟩ := h₅ _ hc _ hu
  have hw' := h₃ _ hc
  have ht := stamp_mem he.1 hb hw' (right_mem_Icc.mpr hh.le)
  rw [mul_comm h₁]
  refine ⟨hw'.contains ha ht.1 ht.2,fun s hs => lt_of_le_of_lt ?_ hρ⟩
  obtain ⟨l,rfl⟩ := stamp_surj he.1 a χ s
  apply (ContinuousMap.norm_le _ hz.le).mpr
  intro X
  by_cases hx : Past a b η χ X (stamp a η χ l)
  · exact (h₄ _ hc _ hu _ ⟨(neg_nonpos.mpr ha.T_pos.le).trans hs.1,hs.2.trans ht.2⟩ X hx).trans h₇.1
  have hy := (stamp_order he.1 a χ).le_iff_le.mp (show stamp a η χ l ≤ stamp a η χ h₁ from hs.2)
  have herr := (h₆ _ hc _ hu).after _ hy X hx (by rw [hn' hn]; simp)
  have hd := (response_range (ha.plateau_pos he.1) b χ u .mixed l X).2.trans h₇.2.1
  change (sensitivity a b η χ u) l X ≤ 2 at hd
  have hv := (Logistic.mem (ha.plateau_pos he.1) b χ u .mixed l X).2
  exact le_of_sq_le_sq (by linarith only [hv,h₇.2.2,(abs_le.mp herr).2,
    mul_le_mul_of_nonneg_left hd hε.le]) hz.le


theorem exclusion (ha : a.Valid) (hb : b.Valid a h₁) (hh : 0 < h₁) (hl : ClockExists a)
    (hs : SignalBounds a b χ₀ d) (ho : OrderWith a b χ₀ d J) (hp : Partition a b χ₀ h₁ J)
    (hw : History a b χ₀) (hf : PeakWindow a b χ₀) :
    NoEarlyLargePeak a χ₀ h₁ := by
  intro ρ hr K hK
  have hx := short ha hb hl hs hf hr hK
  by_cases hn : a.p ∉ exceptional
  · filter_upwards [hx,long ha hb hh hl ho hp hw hr hn] with η h₀ h₂ χ hc u hu
    exact ⟨h₀ _ hc _ hu,fun _ => h₂ _ hc _ hu⟩
  filter_upwards [hx] with η h₀ χ hc u hu
  exact ⟨h₀ _ hc _ hu,fun h => (hn h).elim⟩

end Spatial
end DelayedHopf
