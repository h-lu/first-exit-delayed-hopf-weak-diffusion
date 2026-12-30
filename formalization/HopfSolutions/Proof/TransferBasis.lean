module

public import HopfSolutions.Proof.RealSliceWaves
public import HopfSolutions.Proof.SweepRegular
public import HopfSolutions.Proof.FactorBounds
public import HopfSolutions.Proof.TransferClock
public import HopfSolutions.Proof.ArcBound

/-! A common comparison setup and a single order for both the zero disks and the extremum. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf


namespace Transfer

variable {a : Data} {b : Setup} {χ₀ B δ : ℝ}

theorem arc : ArcLaw := Arc.law_of_bound Enclosure.arc_bound

structure Basis (a : Data) (b : Setup) (χ₀ B : ℝ) where
  valid : a.Valid
  phase : Emission.GoodPhase a χ₀
  accuracy : Emission.Accuracy a χ₀ B
  selection : Sweep.Selection a χ₀ B b

theorem basis (ha : a.Valid) : ∃ (b : Setup) (χ₀ B : ℝ), Nonempty (Basis a b χ₀ B) := by
  obtain ⟨χ₀,hc,hv⟩ := Emission.phases ha
  obtain ⟨B,hb,he⟩ := Emission.accuracy ha χ₀
  obtain ⟨b,⟨s⟩⟩ := Sweep.select ha hc hb
  exact ⟨b,χ₀,B,⟨ha,hv,he,s⟩⟩

namespace Basis

abbrev q (p : Basis a b χ₀ B) := p.selection.q
variable (p : Basis a b χ₀ B)
include p

lemma setup : b.Valid a (b.g₀/8) := by
  rw [p.q.cfg.fit.g]
  exact (Emission.configuration_valid p.q.cfg p.q.pos).1

lemma ranges (hd : 0 < δ) (hc : δ ≤ χ₀) :
    Ranges a δ (b.g₀/8) (Real.sqrt a.p/2) :=
  Emission.ranges p.valid hd (fun χ hχ => p.phase χ (hχ.trans hc)) p.setup.2.1

lemma waves (hc : δ ≤ χ₀) : RealWaves a b δ := by
  obtain ⟨K,hk,hw⟩ := Emission.RealAxis.waves p.q.cfg.fit p.q.cfg.pos p.accuracy
  refine ⟨K,hk,?_⟩
  filter_upwards [hw] with η h χ hχ
  exact h χ (hχ.trans hc)

theorem disks :
    ∃ (d : ℕ) (C : Covers), 0 < d ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ),
      0 < δ ∧ δ ≤ χ₀ ∧ OrderWith a b δ d C ∧ SignalBounds a b δ d := by
  obtain ⟨d,C,hd,hh⟩ := Factor.consequence p.q arc p.selection.regular
  refine ⟨d,C,hd,?_⟩
  filter_upwards [Ioc_mem_nhdsGT p.q.phase,hh] with δ h hδ
  exact ⟨h.1,h.2,hδ⟩

end Basis
end Transfer
end DelayedHopf
