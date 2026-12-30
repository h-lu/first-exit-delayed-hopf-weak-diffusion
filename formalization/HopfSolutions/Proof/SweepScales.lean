module

public import HopfSolutions.Proof.SweepErrors
public import HopfSolutions.Proof.SweepSelect

/-! Simultaneous smallness conditions for the mixed problem at complex displacements. -/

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

open Fast
variable {d₀ : Settings a χ₀ h₀ g₀}

def heightBound (a : Data) (M : ℝ) := M+(2+a.Y/a.p)+1

structure Scales (d₀ : Settings a χ₀ h₀ g₀) (b : Setup) (D η : ℝ) : Prop where
  env : Environment a χ₀ (heightBound a d₀.D) D η
  size : 8*physicalCost d₀.ρ d₀.K ≤ b.ball
  proj : smallDegree η ≤ bigDegree b η
  time : Real.exp (-a.p*terminal η) ≤ η
  space : width η ≤ a.σ/8
  mesh : Mesh η (width η)
  force : charge (heatCost a) (terminal η)*(η^2*Fast.forcingCost a) ≤ b.ball/2*√η/4
  shrink : Shrinks (terminal η) (heatCost a) (rateCost a D*√η) (cubicCost χ₀) (b.ball/2*√η)

theorem Selection.scales (h : Selection a χ₀ B b) :
    ∃ D > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), Scales h.d b D η := by
  have ha := h.d.margins.valid
  obtain ⟨D,hD,hd⟩ := environment ha h.q.phase.le (heightBound a h.d.D)
  have hw := ha.σ_pos
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,degree_eventually ((degree_gt ..).le.trans h.fit.degree),
    width_zero.eventually (ge_mem_nhds (by positivity : 0 < a.σ/8)),
    mesh_eventually (by norm_num : (0:ℝ) < 1),terminal_small ha,
    force_eventually (heatCost a) (Fast.forcingCost a) (half_pos h.q.pos),
    shrink_eventually (heatCost a) (rateCost a D) (cubicCost χ₀) (b.ball/2)]
    with η he hm hw' hj ht hf hs
  exact ⟨he,h.ball,hm,ht,hw',by simpa using hj,hf,hs⟩

def vertex (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (ξ : ℂ) :=
  (tip a b η χ X:ℂ)+delta a η X ξ

def fast (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (ξ : ℂ) :=
  coefficients a η χ (vertex a b η χ X ξ) (Modulated.supply a X ξ)

def fastSolution (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (ξ : ℂ) (U : ℂ → Jet) :=
  (fast a b η χ X ξ).solution (smallDegree η) (terminal η) (Fast.projection a b η χ X U)

end Sweep
end DelayedHopf
