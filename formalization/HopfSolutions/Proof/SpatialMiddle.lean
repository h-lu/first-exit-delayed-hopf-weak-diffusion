module

public import HopfSolutions.Proof.SpatialBoundary

/-! An intermediate raw amplitude outside the deletion, uniformly in the height. -/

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

lemma Step.near (hg : 0 < b.g₀) (hs : Step a b η R K) (hk : K*η ≤ b.g₀/2)
    (hx : (x:Space) ∈ (sublevel a η (b.g₀/2))) (hy : |y-x| ≤ R*η) :
    (y:Space) ∈ (sublevel a η b.g₀) ∧ |(gap a η) y-(gap a η) x| ≤ K*η := by
  obtain ⟨hf,hd⟩ := hs _ (Clock.sublevel_mono _ _ (half_le_self hg.le) hx) _ hy
  exact ⟨(Clock.sublevel_iff ..).mpr ⟨hf,by linarith only
    [((Clock.sublevel_iff ..).mp hx).2,(abs_le.mp hd).2,hk]⟩,hd⟩

def Between (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (J : Covers)
    (h M : ℝ) :=
  ∃ x : ℝ, (x:Space) ∈ (sublevel a η (b.g₀/2)) ∧ (x:Space) ∉ (omitted η (J η χ u)) ∧ (Logistic.raw a b η χ u Extraction.mixed) h x ∈ Icc (√(a.p/2)) M

lemma between (ha : a.Valid) (hl : Lattice a b.g₀) (ho : OrderWith a b χ₀ d J)
    (hp : Partition a b χ₀ h₁ J) (hw : PeakWindow a b χ₀)
    (hr : Reach a b h₁) (hr' : r ∈ Ioo 0 h₁) :
    ∃ M > (0:ℝ), Uniform a χ₀ fun η χ u =>
      ∀ h ∈ Icc r h₁, Between a b η χ u J h M := by
  obtain ⟨R,hR,hb⟩ := boundary ha hl ho hp hw hr hr'
  obtain ⟨s,K,hs,hK,hat⟩ := Oscillation.atlas ho
  obtain ⟨B,_,hst⟩ := steps hl hR
  have hA : 0 < ratioCost K R d := by unfold ratioCost; positivity
  have hP := ha.p_pos
  refine ⟨ratioCost K R d*Real.exp (a.p*B)*√a.p,by positivity,?_⟩
  filter_upwards [eta_small,hb,hat,hst,scale R hs,scale B (half_pos hl.1)]
    with η he h₀ h₂ h₃ h₄ h₅ χ hc u hu h hh
  obtain ⟨x,hx,hx',y,hy,ht⟩ := h₀ _ hc _ hu h hh
  have hx₀ := Clock.sublevel_mono _ _ (half_le_self hl.1.le) hx'
  obtain ⟨hy₀,hd⟩ := h₃.near hl.1 h₅.le hx' ht
  have hh' := across (h₂ _ hc _ hu) hR he.1 h₄.le hx₀ ht hy.1
  have hr₁ := raw_ratio ha he.1 (abs_le.mp hd).2 hA.le hh' h
  exact ⟨x,hx',hx.1,large_raw ha he.1 hx₀ hx.2,hr₁.trans
    (mul_le_mul_of_nonneg_left (small_raw ha he.1 hy₀ hy.2) (by positivity))⟩

end Spatial
end DelayedHopf
