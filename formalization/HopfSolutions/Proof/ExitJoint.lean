module

public import HopfSolutions.Proof.ExitBase

/-! Intersecting the admissible height windows before fixing the range of observation levels. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Exit

variable {a : Data} {b : Setup} {χ₀ χ η v H K D B δ h₁ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {d : ℕ}

structure Joint (a : Data) (b : Setup) (χ₀ h₁ ρ₀ v : ℝ)
    (d : ℕ) (J : Covers) (V : Variations) : Prop extends Base a b χ₀ v d J V where
  validAt : b.Valid a h₁
  range : Ranges a χ₀ h₁ ρ₀
  reach : Spatial.Reach a b h₁
  distribution : DistributionBounds a h₁ ρ₀
  persistent : Persistence a b χ₀ h₁ v J

lemma restrict (hp : Persistence a b χ₀ H v J) (hh : h₁ ≤ H) :
    Persistence a b χ₀ h₁ v J := by
  obtain ⟨h₂,C,K,hc,ht,hk,h⟩ := hp
  exact ⟨h₂,C,K,by linarith,ht,hk,h⟩

theorem Base.joint (q : Base a b χ₀ v d J V) (hH : 0 < H) (hp : Persistence a b χ₀ H v J) :
    ∃ h₁ ρ₀, Joint a b χ₀ h₁ ρ₀ v d J V := by
  obtain ⟨R,hR,hg,_,hr⟩ := Clock.short_range q.valid q.clock
  obtain ⟨T,hT,ht,hd⟩ := Clock.distribution q.valid q.clock
  let h := min (min T (R/2)) H
  have hh : 0 < h := lt_min (lt_min hT (half_pos hR)) hH
  have h₀ : h ≤ T := (min_le_left ..).trans (min_le_left ..)
  have h₂ : h ≤ R/2 := (min_le_left ..).trans (min_le_right ..)
  obtain ⟨ρ,hρ,hρ',h₃⟩ := hd h ⟨hh,h₀⟩
  have hb := q.setup
  have hv : b.Valid a h := ⟨hb.1,hb.2.1,h₀.trans_lt ht,hb.2.2.2⟩
  have h₄ : Ranges a χ₀ h ρ := ⟨q.ranges.1,hh,hρ,hρ',q.ranges.2.2.2.2⟩
  have h₅ : Spatial.Reach a b h := ⟨R,⟨by linarith,by linarith⟩,hr⟩
  exact ⟨h,ρ,q,hv,h₄,h₅,h₃ ρ ⟨hρ,le_rfl⟩,restrict hp (min_le_right ..)⟩

namespace Joint

variable (p : Joint a b χ₀ h₁ ρ₀ v d J V)
include p

lemma point : PointComparison a b χ₀ h₁ v J V := by
  obtain ⟨_,_,_,s⟩ := p.supply
  have hw := s.logWindow p.signal p.threshold.1 p.threshold.2
  exact Logistic.point p.valid p.clock p.range.2.1 p.validAt.2.2.1 p.threshold.1 p.signal hw p.persistent

lemma regions : Spatial.Partition a b χ₀ h₁ J :=
  Spatial.partition p.valid p.validAt p.order p.threshold.1 p.scales p.point

lemma integral : IntegralComparison a b χ₀ h₁ J :=
  Spatial.integral p.valid p.validAt p.clock p.flow p.waves p.window p.read p.regions

lemma envelope : Spatial.Distribution a b χ₀ h₁ :=
  Spatial.distribution p.valid p.prepared p.cover p.regions p.window p.read

lemma comparison : MassComparison a b χ₀ h₁ :=
  Spatial.comparison p.valid p.validAt p.clock p.prepared p.cover p.read p.envelope p.integral
    (Spatial.lower p.valid p.clock p.cover p.regions p.window p.scales p.reach p.read)

lemma refined : RefinedBulk a b χ₀ h₁ ρ₀ .mixed ∧
    (Replacement a b χ₀ h₁ → RefinedBulk a b χ₀ h₁ ρ₀ .forced) :=
  Invert.refined p.valid p.validAt p.range.2.1 p.clock p.distribution p.envelope p.quiet
    p.comparison p.read

lemma leading : LeadingLaws a χ₀ h₁ ρ₀ :=
  Invert.leading p.valid p.validAt p.clock p.range p.distribution p.flow p.quiet
    (Invert.core p.valid p.comparison p.read (e := .mixed) trivial) p.signal p.peak p.refined.1

lemma exclude : NoEarlyLargePeak a χ₀ h₁ :=
  Spatial.exclusion p.valid p.validAt p.range.2.1 p.clock.2.1 p.signal p.cover p.regions
    p.history p.window

lemma replace (hn : a.p ∉ exceptional) : Replacement a b χ₀ h₁ :=
  Spatial.replacement p.valid hn p.signal p.prepared p.read h₁

end Joint

end Exit
end DelayedHopf
