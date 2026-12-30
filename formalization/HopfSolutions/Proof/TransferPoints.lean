module

public import HopfSolutions.Proof.FastRead

/-! Pointwise estimates for the actual amplitudes and the joint interference criterion. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Transfer

open Emission Completion

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s u L₀ M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample}

lemma point_bounds (fit : d₀.Fits B b) (hb : 0 < B) (hc : 0 < χ₀)
    (hp : 0 < b.ball) (hA : 8*physicalCost d₀.ρ d₀.K ≤ b.ball) :
    ∃ K > (0:ℝ), PointBounds a b χ₀ K := by
  obtain ⟨D,hD,hd⟩ := Fast.estimates fit hb hc hp hA
  refine ⟨_,add_pos (Fast.project_pos d₀ b) (Fast.total_pos d₀ hc hD b),?_⟩
  filter_upwards [hd 1 one_pos] with η h χ hχ u hu X hx
  exact (h χ hχ u hu X hx).point hc hD

namespace Choice
variable (q : Choice a χ₀ B b)
include q

lemma lattice : Lattice a b.g₀ := (configuration_valid q.cfg q.pos).2

lemma points : ∃ K > (0:ℝ), PointBounds a b χ₀ K :=
  point_bounds q.cfg.fit q.cfg.pos q.phase q.pos q.ball

lemma phase_test (law : ArcLaw) : PhaseTest a b := by
  obtain ⟨_,_,hd⟩ := q.points
  exact Transfer.phase_test q.phase q.prepared q.lattice (radiation q.cfg law) hd

lemma lower (law : ArcLaw) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), a.p ∉ exceptional → Lower a b δ := by
  by_cases hn : a.p ∉ exceptional
  · obtain ⟨_,_,hd⟩ := q.points
    exact (lower_eventually q.phase q.prepared q.lattice (radiation q.cfg law) hd hn).mono
      fun _ h _ => h
  exact Eventually.of_forall fun _ hh => False.elim (hn hh)

lemma prepared_at (hδ : δ ≤ χ₀) : Prepared a b δ := by
  refine ⟨q.prepared.1,fun M hM => ?_⟩
  filter_upwards [q.prepared.2 M hM] with η h χ hχ
  exact h χ (hχ.trans hδ)

lemma variations_at (hδ : δ ≤ χ₀) :
    VariationLaw a b δ (Fast.variations a (enlarge b)) := by
  intro M hM
  filter_upwards [Fast.variation_law q M hM] with η h χ hχ
  exact h χ (hχ.trans hδ)

end Choice

end Transfer
end DelayedHopf
