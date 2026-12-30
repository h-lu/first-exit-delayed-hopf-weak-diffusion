module

public import HopfSolutions.Proof.SweepWindow

/-! Uniform regularity of the two readouts for the finite-order and extremum arguments. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Passage Tracks Carrier Scaled Modal
open DelayedHopf.Growth hiding amp part
open Segment
open Spectral hiding second

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c ξ : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}

variable {n : ℤ}

open ZeroMode
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

open Completion
variable {D Y w₀ R₀ M₀ : ℝ} {q : Bool} {u₀ : Trajectory} {J₀ : DiskFlow.Pair}

variable {h₀ g₀ : ℝ}

theorem Selection.regular (h : Selection a χ₀ B b) : Factor.Regular a b χ₀ := by
  obtain ⟨D,hD,hd⟩ := h.scales
  obtain ⟨r,M,hr,_,hl⟩ := Clock.local_lattice h.q.lattice
  let R := min r (h.d.s/2)
  let K := projectCost h.d b + mixCost h.d b D
  have hp := h.d.positive
  have hR : 0 < R := lt_min hr (half_pos hp)
  have hK : 0 < K := add_pos (project_pos ..) (total_pos h.d h.q.phase hD b)
  have hh : Uniform a χ₀ fun η χ u => ∀ x : ℝ, (x:Space) ∈ sublevel a η b.g₀ →
      ContinuousAt (fun y : ℝ => (signal a b η χ u y).2) x ∧
      ∃ f, Factor.Window a b η χ u x R K f := by
    filter_upwards [hd,hl,h.fit.uniform h.q.cfg.pos,h.q.prepared.2 b.ball le_rfl]
      with η he ht hu hs χ hc u hv x hx
    obtain ⟨A,W,v,_,_,_,hf⟩ := hu χ hc u hv
    obtain ⟨f⟩ := hf x hx
    have hj := (hs χ hc u hv).2.2
    exact ⟨f.smooth he ht hj hr,_,f.window he ht hj h.q.phase (min_le_left ..)
      (lt_of_le_of_lt (min_le_right ..) (half_lt_self hp))⟩
  exact ⟨hh.mono fun _ hh' χ hc u hv x hx => (hh' χ hc u hv x hx).1,R,K,hR,hK,
    hh.mono fun _ hh' χ hc u hv x hx => (hh' χ hc u hv x hx).2⟩

end Sweep
end DelayedHopf
