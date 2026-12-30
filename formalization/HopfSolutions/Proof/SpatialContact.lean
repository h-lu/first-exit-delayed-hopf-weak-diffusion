module

public import HopfSolutions.Proof.SpatialLoss

/-! A pair of available points on opposite sides of a level and across a short distance. -/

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

def closeTo (U : Set ℝ) (r : ℝ) := ⋃ x ∈ U, Metric.ball x r

lemma closeTo_open (U : Set ℝ) (r : ℝ) : IsOpen (closeTo U r) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball

lemma contact {U W : Set ℝ} (hr : 0 < r) (hu : U.Nonempty) (hw : W.Nonempty)
    (hd : ∀ x : ℝ, ∃ y ∈ U ∪ W, |y-x| < r) :
    ∃ x ∈ U, ∃ y ∈ W, |y-x| ≤ 2*r := by
  have hs : (univ : Set ℝ) ⊆ closeTo U r ∪ closeTo W r := by
    intro x _
    obtain ⟨y,hy,h⟩ := hd x
    have hm : x ∈ Metric.ball y r := by rwa [Metric.mem_ball,dist_comm,Real.dist_eq]
    rcases hy with hy|hy
    · exact Or.inl (mem_iUnion₂.mpr ⟨y,hy,hm⟩)
    exact Or.inr (mem_iUnion₂.mpr ⟨y,hy,hm⟩)
  have hn (S : Set ℝ) (h : S.Nonempty) : (univ ∩ closeTo S r).Nonempty := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x,mem_univ _,mem_iUnion₂.mpr ⟨x,hx,Metric.mem_ball_self hr⟩⟩
  obtain ⟨z,_,hu',hw'⟩ := isPreconnected_univ _ _ (closeTo_open U r) (closeTo_open W r)
    hs (hn U hu) (hn W hw)
  obtain ⟨x,hx,h₁⟩ := mem_iUnion₂.mp hu'
  obtain ⟨y,hy,h₂⟩ := mem_iUnion₂.mp hw'
  rw [Metric.mem_ball,Real.dist_eq] at h₁ h₂
  exact ⟨x,hx,y,hy,by linarith [abs_sub_le y z x,abs_sub_comm y z]⟩

lemma available (he : 0 < η) (hs : MeasurableSet S) (hl : 2*π*dx.real S ≤ K*η)
    (hr : (K+1)*η ≤ 2*π) (x : ℝ) :
    ∃ y : ℝ, (y:Space) ∉ S ∧ |y-x| < (K+1)*η := by
  by_contra! hn
  have hh : (K+1/2)*η ≤ 2*π*dx.real S := by
    apply Clock.arc_lower hs (x := x) (by linarith)
    intro y hy
    by_contra h₀
    have h₁ := hn y h₀
    rw [abs_of_pos (sub_pos.mpr hy.1)] at h₁
    linarith [hy.2]
  linarith

end Spatial
end DelayedHopf
