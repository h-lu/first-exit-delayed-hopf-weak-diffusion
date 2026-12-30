module

public import HopfSolutions.Proof.InvertAdvance

/-! The common data to be used for the peak, the bulk, and the persistence interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Exit

variable {a : Data} {b : Setup} {χ₀ χ η v H K D B δ h₁ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {d : ℕ}

structure Base (a : Data) (b : Setup) (χ₀ v : ℝ) (d : ℕ) (J : Covers) (V : Variations) : Prop where
  valid : a.Valid
  setup : b.Valid a (b.g₀/8)
  order : 0 < d
  threshold : v ∈ Ioo 0 (√a.p/10)
  ranges : Ranges a χ₀ (b.g₀/8) (√a.p/2)
  phase : χ₀ ≤ a.p/4
  clock : Lattice a b.g₀
  prepared : Prepared a b χ₀
  waves : RealWaves a b χ₀
  signal : SignalBounds a b χ₀ d
  cover : OrderWith a b χ₀ d J
  variation : VariationLaw a b χ₀ V
  scales : TwoScales a b χ₀ d J V
  supply : ∃ K D H, Saturate.Supply a b χ₀ V K D H
  read : Uniform a χ₀ (Spatial.Readable a b)

theorem base (ha : a.Valid) : ∃ b χ₀ v d J V, Base a b χ₀ v d J V := by
  obtain ⟨b,χ₀,B,hw,⟨p⟩⟩ := Transfer.wide_basis ha
  obtain ⟨d,C,hd,h⟩ := p.disks
  have h₀ := ha.p_pos
  obtain ⟨δ,⟨hδ,hc,ho,hs⟩,h₁',h₂⟩ := (h.and
    ((eta_tendsto.eventually_le_const (Spin.angle_pos ha)).and
      (eta_tendsto.eventually_le_const (show 0 < a.p/4 by positivity)))).exists
  have hl := p.q.lattice
  have hv := p.q.variations_at hc
  have h₃ := Real.sqrt_pos.mpr h₀
  have ht : √a.p/20 ∈ Ioo 0 (√a.p/10) := ⟨by positivity,by linarith⟩
  exact ⟨b,δ,_,d,C,_,ha,p.setup,hd,ht,p.ranges hδ hc,h₂,hl,p.q.prepared_at hc,
    p.waves hc,hs,ho,hv,Oscillation.uniform p hw hc ho hv hs,Saturate.supply p hc h₁' hv,
    Spatial.read ha hl p.selection.regular hc⟩

namespace Base

variable (q : Base a b χ₀ v d J V)
include q

lemma flow : NonlinearFlow a χ₀ := DampingEnergy.nonlinearFlow q.valid χ₀

lemma history : Peak.History a b χ₀ :=
  Peak.history q.valid q.ranges.1 q.setup q.clock.2.1 q.waves

lemma full : Peak.Full a b χ₀ := by
  obtain ⟨_,_,_,s⟩ := q.supply
  exact Peak.full q.valid q.setup q.clock.2.1 q.signal q.history
    (Peak.post s q.clock.2.1 q.signal q.scales q.threshold.1 q.threshold.2)

lemma window : PeakWindow a b χ₀ := q.full.window q.valid q.signal

lemma peak : RefinedPeak a b χ₀ .mixed :=
  Peak.Approximation.refined q.valid q.setup q.clock.2.1 q.signal (Peak.approximation q.valid q.full)

lemma quiet : Spatial.Quiet a χ₀ :=
  Spatial.quiet q.valid q.setup q.clock q.flow q.history

end Base

end Exit
end DelayedHopf
