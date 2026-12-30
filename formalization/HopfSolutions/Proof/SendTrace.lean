module

public import HopfSolutions.Proof.SendMoment

/-! Agreement of the two analytic entrance traces on the closed vertical wall. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

lemma trace_unique (ha : a.Valid) (hxy : x < y)
    (hg : SectionOf a η u₀ x (a.p*(y-x)) G)
    (hg' : SectionOf a η u₀ x (a.p*(y-x)) G') (hz : z ∈ wall a x y) :
    G z = G' z := by
  obtain ⟨R,hr,hh,he⟩ := hg
  obtain ⟨S₀,hs,hh',he'⟩ := hg'
  have h₁ := Section.wall_strip (a := a) (x := x) (y := y) hr le_rfl
  have h₂ := Section.wall_strip (a := a) (x := x) (y := y) hs le_rfl
  have hw : (x:ℂ) ∈ wall a x y := ⟨axis ha (left_mem_Icc.mpr hxy.le),rfl⟩
  funext j
  refine Theta.real_germ ((hh j).mono h₁) ((hh' j).mono h₂)
    (Section.wall_convex ..).isPreconnected hw ?_ hz
  filter_upwards [Metric.ball_mem_nhds x hr,Metric.ball_mem_nhds x hs] with t ht hu
  rw [Metric.mem_ball,Real.dist_eq] at ht hu
  exact ((he t ht).2 j).trans ((he' t hu).2 j).symm

lemma entry_unique (ha : a.Valid) (hxy : x < y)
    (hg : SectionOf a η u₀ x (a.p*(y-x)) G)
    (hg' : SectionOf a η u₀ x (a.p*(y-x)) G') (hz : z ∈ wall a x y) (X : Space) (m : ℕ) :
    entry a η X m G z = entry a η X m G' z := by
  have hc : conj z ∈ wall a x y := ⟨mirror hz.1,hz.2⟩
  have h₁ := trace_unique ha hxy hg hg' hz
  have h₂ := trace_unique ha hxy hg hg' hc
  funext i n d
  cases i <;> simp only [entry,truncate,initialJet,bandTaylor,h₁,h₂]

end Emission
end DelayedHopf
