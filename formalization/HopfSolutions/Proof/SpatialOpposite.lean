module

public import HopfSolutions.Proof.SpatialTransition

/-! Uniform existence of both tests near a minimum and near a higher level. -/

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

def Reach (a : Data) (b : Setup) (h₁ : ℝ) :=
  ∃ H ∈ Ioo h₁ (b.g₀/2), ∀ᶠ η in 𝓝[>] (0:ℝ), cdf a η H < 1

lemma gap_point (ha : a.Valid) (hm : IsLeast (times a η) (tStar a η))
    (hH : 0 ≤ H) (hf : cdf a η H < 1) :
    ∃ x : ℝ, (x:Space) ∈ sublevel a η H ∧ (gap a η) x = H := by
  obtain ⟨x,hx⟩ := Clock.level_point ha hm hH le_rfl hf
  exact ⟨x,le_of_eq hx,by rw [gap,tx,hx,WithTop.untopD_coe,add_sub_cancel_left]⟩

lemma touch (hg : 0 < b.g₀)
    (hh : h+cut C η ≤ b.g₀/2)
    (hH : H ≤ b.g₀) (h₀ : ∃ x : ℝ, (x:Space) ∈ sublevel a η 0 ∧ (gap a η) x = 0)
    (h₁' : ∃ x : ℝ, (x:Space) ∈ sublevel a η H ∧ (gap a η) x = H)
    (hstep : Step a b η R B) (hl : B*η ≤ h-cut C η) (hu : h+cut C η+B*η < H)
    (hd : ∀ x : ℝ, ∃ y : ℝ, (y:Space) ∉ (omitted η (J η χ u)) ∧ |y-x| < R*η) (hr : 0 < R*η)
    (high : ∀ x : ℝ, (x:Space) ∈ (sublevel a η (h-cut C η)) → (x:Space) ∉ (omitted η (J η χ u)) → x ∈ High a b η χ u J h)
    (low : ∀ x : ℝ, (x:Space) ∉ (sublevel a η (h+cut C η)) → (profile a b η χ u Extraction.mixed) h x < a.p/2) :
    Boundary a b η χ u J h (2*R) := by
  have hn : (High a b η χ u J h).Nonempty := by
    obtain ⟨x,hx,hg'⟩ := h₀
    obtain ⟨y,hy,hxy⟩ := hd x
    obtain ⟨hf,hs⟩ := hstep x (Clock.sublevel_mono _ _ hg.le hx) y hxy.le
    exact ⟨y,high y ((Clock.sublevel_iff ..).mpr
      ⟨hf,by linarith only [hg',hl,(abs_le.mp hs).2]⟩) hy⟩
  have hn' : (Low a b η χ u J h).Nonempty := by
    obtain ⟨x,hx,hg'⟩ := h₁'
    obtain ⟨y,hy,hxy⟩ := hd x
    obtain ⟨_,hs⟩ := hstep x (Clock.sublevel_mono _ _ hH hx) y hxy.le
    refine ⟨y,hy,low y (fun h₃ => ?_)⟩
    linarith only [hg',hu,(abs_le.mp hs).1,((Clock.sublevel_iff ..).mp h₃).2]
  have dense (x : ℝ) : ∃ y ∈ High a b η χ u J h ∪ Low a b η χ u J h, |y-x| < R*η := by
    obtain ⟨y,hy,hxy⟩ := hd x
    exact ⟨y,match le_or_gt (a.p/2) ((profile a b η χ u Extraction.mixed) h y) with
      | .inl h₀ => Or.inl ⟨hy,h₀⟩
      | .inr h₀ => Or.inr ⟨hy,h₀⟩,hxy⟩
  obtain ⟨x,hx,y,hy,ht⟩ := contact hr hn hn' dense
  refine ⟨x,hx,Clock.sublevel_mono a η hh (Classical.byContradiction fun h₀ => (low x h₀).not_ge hx.2),
    y,hy,by rwa [mul_assoc]⟩

end Spatial
end DelayedHopf
