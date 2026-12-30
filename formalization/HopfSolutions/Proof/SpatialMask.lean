module

public import HopfSolutions.Proof.SpatialCross

/-! The change of the sublevel indicator is confined to a small measurable strip. -/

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

def exterior (a : Data) (η h : ℝ) (f : Space → ℝ) :=
  (sublevel a η h)ᶜ.indicator f

lemma outside (hx : X ∉ sublevel a η h) (f) : exterior a η h f X = f X :=
  indicator_of_mem hx _

lemma inside (hx : X ∈ sublevel a η h) (f) : exterior a η h f X = 0 :=
  indicator_of_notMem (show X ∉ (sublevel a η h)ᶜ from fun hn => hn hx) _

lemma exterior_abs (a η h f X) : |exterior a η h f X| ≤ |f X| := by
  by_cases hx : X ∈ sublevel a η h
  · rw [inside hx,abs_zero]; exact abs_nonneg _
  rw [outside hx]

lemma exterior_int (ha : a.Valid) (hi : Integrable f dx) (h) :
    Integrable (exterior a η h f) dx :=
  hi.indicator (Clock.closed_sublevel ha _ _).measurableSet.compl

lemma same_side (hs : Step a b η 1 K) (ht : h ≤ b.g₀)
    (hy : |y| ≤ η) (hx : X ∉ Clock.strip a η h (K*η)) :
    X ∈ sublevel a η h ↔ X+(y:Space) ∈ sublevel a η h := by
  obtain ⟨x,rfl⟩ := representative X
  rw [← AddCircle.coe_add]
  have h₀ : |(x+y)-x| ≤ 1*η := by rwa [add_sub_cancel_left,one_mul]
  have h₁' := Clock.sublevel_mono a η ht
  constructor
  · intro hx'
    obtain ⟨hf,hg⟩ := hs _ (h₁' hx') _ h₀
    obtain ⟨hx₀,hg₀⟩ := (Clock.sublevel_iff ..).mp hx'
    apply (Clock.sublevel_iff ..).mpr
    refine ⟨hf,?_⟩
    by_contra! hn
    exact hx ⟨hx₀,by rw [abs_of_nonpos (sub_nonpos.mpr hg₀)]; linarith [(abs_le.mp hg).2]⟩
  intro hx'
  obtain ⟨hf,hg⟩ := hs _ (h₁' hx') x (by rwa [abs_sub_comm])
  have hg₀ := ((Clock.sublevel_iff ..).mp hx').2
  apply (Clock.sublevel_iff ..).mpr
  refine ⟨hf,?_⟩
  by_contra! hn
  exact hx ⟨hf,by rw [abs_of_pos (sub_pos.mpr hn)]; linarith [(abs_le.mp hg).2]⟩

lemma mask_pair (hd : 0 ≤ D) (hb : ∀ X, |f X| ≤ B)
    (hf : ∀ X, |f X+f (X+Y)| ≤ D)
    (hs : ∀ X ∉ S, X ∈ sublevel a η h ↔ X+Y ∈ sublevel a η h) (X) :
    |exterior a η h f X+exterior a η h f (X+Y)| ≤ onSet S (2*B) X+D := by
  by_cases hx : X ∈ S
  · rw [onSet_mem hx,two_mul B]
    apply (abs_add_le ..).trans
    exact le_add_of_le_of_nonneg (add_le_add ((exterior_abs ..).trans (hb _))
      ((exterior_abs ..).trans (hb _))) hd
  rw [onSet_out hx,zero_add]
  by_cases hy : X ∈ sublevel a η h
  · rw [inside hy,inside ((hs X hx).mp hy),zero_add,abs_zero]; exact hd
  rw [outside hy,outside (mt (hs X hx).mpr hy)]
  exact hf X

end Spatial
end DelayedHopf
