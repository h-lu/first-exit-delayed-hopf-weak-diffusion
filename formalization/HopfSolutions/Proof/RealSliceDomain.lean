module

public import HopfSolutions.Proof.RealSliceWidth

/-! Uniform domain of comparison for the two triangles. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {t₀ Z : ℝ}

def leftTime (a : Data) (b : Setup) (η χ : ℝ) (X : Space) :=
  slow a η (frame a b η χ X).left

def rightTime (a : Data) (b : Setup) (η χ : ℝ) (X : Space) :=
  slow a η (frame a b η χ X).right

lemma Analysis.domain (e : Analysis d₀ b B η χ X u₀) (hk : 1 ≤ K)
    (hb : LocalPDE.reserve a χ₀ K ≤ B) (h : RoomAt a b η) :
    LocalPDE.Domain a χ₀ η B K (leftTime a b η χ X) (rightTime a b η χ X) (b.Rstar*η/4) := by
  have he := e.run.data.room.ep
  have hr := mul_pos e.fit.Rpos he
  refine ⟨e.run.shape.valid,hk,hb,⟨by positivity,h.width⟩,by linarith [h.small],
    ?_,slow_mono he e.run.shape.ordered,e.window,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right (radius_lower e.fit) he.le]
  unfold rightTime leftTime slow
  linarith only [mul_le_mul_of_nonneg_left e.run.data.width (pow_pos he 3).le]

def Agreement (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (u₀ : Trajectory)
    (U : ℂ → Jet) : Prop :=
  ∀ t ∈ Icc (frame a b η χ X).left (frame a b η χ X).right,
    ∀ Z : ℝ, |Z| ≤ b.Rstar*η/4 →
      ‖u₀ (slow a η t) (X+(Z:Space)) -
        Rebuild.value (bigDegree b η) (N a η) X Z (line (U t) .direct)‖ ≤ Real.exp (-1/η)

lemma Analysis.agreement (e : Analysis d₀ b B η χ X u₀) (hk : 1 ≤ K)
    (hb : LocalPDE.reserve a χ₀ K ≤ B) (h : RoomAt a b η)
    (q : LocalPDE.Solution a η χ K H u₀)
    (f : LocalPDE.Tolerance η B K H (Rebuild.gradCost a b)) :
    Agreement a b η χ X u₀ e.U := by
  have p := e.run.slice e.run.extended
  have g := Rebuild.approx p e.run.shape.ordered.le e.run.shape.height.le e.record
    d₀.radius d₀.price e.precision (by linarith [h.small])
  intro t ht Z hZ
  have hi := (slow_mono (a := a) f.pos).monotone.mapsTo_Icc ht
  have hh := LocalPDE.compare g (e.domain hk hb h) p.phase q f
    (fun _ hs _ hx => Rebuild.real_grad p h.frequency (mem_Icc_of_Ioo hs) (abs_le.mpr hx))
    hi (show |Z|+b.Rstar*η/4 ≤ b.Rstar*η/2 by linarith)
  simpa only [Rebuild.interp,Rebuild.clock_slow a f.pos] using hh

end Emission
end DelayedHopf
