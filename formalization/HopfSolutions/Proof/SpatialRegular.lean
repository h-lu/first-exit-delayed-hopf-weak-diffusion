module

public import HopfSolutions.Proof.PeakOrdinary

/-! Measurability of both logistic profiles, including at vanishing seeds. -/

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

local notation "P₀" => (plateau a η)
local notation "I₀" => (sublevel a η b.g₀)
local notation "W₀" => (profile a b η χ u e)
local notation "W₁" => (profile a b η χ u Extraction.mixed)
local notation "W₂" => (profile a b η χ u Extraction.forced)
local notation "D₁" => (sensitivity a b η χ u)
local notation "T₁" => (stamp a η χ)
local notation "B₁" => (omitted η (J η χ u))
local notation "Z₁" => (signal a b η χ u)
local notation "γ₁" => (gap a η)
local notation "r₁" => (Logistic.raw a b η χ u e)

lemma descend (hf : ContinuousAt (fun y : ℝ => f y) x) :
    ContinuousAt f (x:Space) := by
  have h : IsOpenQuotientMap (fun y : ℝ => (y:Space)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  unfold ContinuousAt Tendsto
  rw [← h.map_nhds_eq x,Filter.map_map]
  exact hf

def Readable (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) :=
  ∀ e h, Measurable (profile a b η χ u e h)

lemma readable (hp : 0 < P₀) (hs : MeasurableSet I₀)
    (hr : ∀ x : ℝ, (x:Space) ∈ I₀ → ∀ e h,
      ContinuousAt (fun y : ℝ => Logistic.raw a b η χ u e h y) x) :
    Readable a b η χ u := by
  intro e h
  let g := fun X => Logistic.curve P₀ (Logistic.raw a b η χ u e h X)
  have hc : ContinuousOn g I₀ := by
    intro X hx
    let x := (AddCircle.equivIco (2*π) 0 X).val
    have he : (x:Space) = X := AddCircle.coe_equivIco
    have ht : ContinuousAt (Logistic.raw a b η χ u e h) X := by
      rw [← he] at hx ⊢
      exact descend (hr _ hx e h)
    have hh := ht.pow 2
    exact ((hh.const_mul P₀).div (hh.const_add P₀) (add_pos_of_pos_of_nonneg hp (sq_nonneg _)).ne').continuousWithinAt
  have heq : profile a b η χ u e h = (I₀).piecewise g (fun _ => 0) := by
    ext X
    by_cases hx : X ∈ I₀
    · rw [piecewise_eq_of_mem _ _ _ hx,Logistic.profile_eq hp hx]
    rw [piecewise_eq_of_notMem _ _ _ hx,Logistic.outside hx]
  rw [heq]
  exact hc.measurable_piecewise continuousOn_const hs

theorem read (ha : a.Valid) (hl : Lattice a b.g₀) (hr : Factor.Regular a b χ₀)
    (hc : δ ≤ χ₀) : Uniform a δ (Readable a b) := by
  obtain ⟨r,M,hr',_,hh⟩ := Clock.local_lattice hl
  obtain ⟨hf,R,K,hR,_,hw⟩ := hr
  filter_upwards [eta_small,hh,hw,hf] with η he hl' h₀ h₁ χ hχ u hu
  have hχ' := hχ.trans hc
  apply readable (ha.plateau_pos he.1) (Clock.closed_sublevel ha _ _).measurableSet
  intro x hx e h
  have hg := Factor.gap_cont hl' hl.1 hr' hx
  refine ContinuousAt.mul ?_ ((((hg.const_sub h).div_const η).const_mul a.p).rexp)
  apply ContinuousAt.const_mul
  apply ContinuousAt.norm
  cases e with
  | mixed =>
    obtain ⟨_,hw'⟩ := h₀ _ hχ' _ hu _ hx
    exact hw'.cont hR
  | forced => exact h₁ _ hχ' _ hu _ hx

end Spatial
end DelayedHopf
