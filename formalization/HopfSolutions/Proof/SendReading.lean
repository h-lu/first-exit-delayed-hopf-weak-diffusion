module

public import HopfSolutions.Proof.SendAllowance

/-! Joint access to the frozen estimates at the original radius and the sharp central value. -/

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
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample} {ζ : ι → ℂ} {q : Bool}

open Hyperbolic

def depth (a : Data) (z : ℂ) := ‖z/a.Λ‖
def dist₀ (a : Data) (o : Sample) (z : ℂ) := o.η * depth a z
def space₀ (a : Data) (b : Setup) (o : Sample) (z : ℂ) :=
  (moving a b o).rad b o.η (o.time a z).re

lemma gap_id (a : Data) (o : Sample) (z : ℂ) :
    shiftedGap a o.η o.χ o.X (o.time a z) = (o.η:ℂ)*(z/a.Λ) :=
  (gap_eq ..).trans (mul_div_assoc ..)

lemma gap_size (h : o.Valid a b) (z : ℂ) :
    ‖shiftedGap a o.η o.χ o.X (o.time a z)‖ = dist₀ a o z := by
  rw [gap_id,norm_mul,Complex.norm_real,Real.norm_of_nonneg h.1.le]
  rfl

structure Reading (a : Data) (b : Setup) (o : Sample) (z : ℂ) (K C : ℝ) : Prop where
  ok : o.Valid a b
  radius : 0 < space₀ a b o z
  scale : o.η ≤ dist₀ a o z
  odd : ∃ P : Channel → Side → ℕ → ℂ,
    JetBound (bigDegree b o.η) (space₀ a b o z) (K*o.η/Real.rpow (dist₀ a o z) (3/2))
      (oddDifference (bigDegree b o.η) o.η (o.U (o.time a z)) P) ∧
    ∀ i j, ‖P i j 0 - diagonal a o.η o.χ o.X (o.η*(z/a.Λ)) i j‖ ≤
      C/Real.sqrt (dist₀ a o z)*(cube (dist₀ a o z)+logPrice o.η (dist₀ a o z))
  even : JetBound (bigDegree b o.η) (space₀ a b o z) (K*o.η/dist₀ a o z)
    (highEven o.η (o.U (o.time a z)))
  zero : let E := forcedError a o.η o.X (bigDegree b o.η) (space₀ a b o z) (o.U (o.time a z))
         E .direct + E .reflected ≤ K*Real.rpow (o.η/dist₀ a o z) (2/3) ∧
         E .reflected ≤ K*o.η/dist₀ a o z ∧
         (z.im ≤ 0 → E .direct ≤ K*o.η*(1+Real.log (dist₀ a o z/o.η))/dist₀ a o z)

lemma Family.compare (h : Family a b ω l) (fit : d₀.Fits B b) (hb : 0 < B) :
    ∀ᶠ j in l, ∃ A W v, CarrierPair a (ω j).η (ω j).χ A ∧
      ContinuedFamily a (ω j).η (ω j).χ A W ∧ Corrector a (ω j).χ v ∧
      LocalBounds a b (ω j).η (ω j).χ W v (ω j).X (moving a b (ω j)) (ω j).U d₀.ρ
        (d₀.bound b) := by
  have hc : Tendsto (fun j => |(ω j).χ|) l (𝓝 0) := by simpa using h.phase.abs
  filter_upwards [h.eta.eventually (fit.uniform hb),hc.eventually (ge_mem_nhds d₀.levels.phase),
    h.ok,h.analysis fit hb] with j hj hh hv he
  obtain ⟨e⟩ := he
  obtain ⟨_,A,W,v,hA,hW,hv',h₀⟩ := hj _ hh _ hv.2.2.1
  obtain ⟨G,U,_,hu,hl,_,_⟩ := h₀ (ω j).X
  refine ⟨A,W,v,hA,hW,hv',?_⟩
  have h₁ := e.agrees hv.2.1 hv.2.2.2.1
  have h₂ := e.agrees hv.2.1 (hu hv.2.1)
  intro t ht
  rw [h₁ ht,← h₂ ht]
  exact hl t ht

end Emission
end DelayedHopf
