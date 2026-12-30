module

public import HopfSolutions.Proof.SweepUniform

/-! Removal of the cutoff and norm estimates, uniform over the center disk. -/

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

variable {d₀ : Settings a χ₀ h₀ g₀}
namespace Family
variable (f₀ : Family d₀ b η χ B X u₀ A W v)
local notation "F₀" => (frame a b η χ X)
include f₀

omit f₀ in
lemma mirror (hz : ‖ξ‖ < d₀.s) : ‖conj ξ‖ < d₀.s := by simpa

lemma extended (hz : ‖ξ‖ < d₀.s) :
    ∀ z ∈ slab a (F₀).left (F₀).right (F₀).right, gauge a b η d₀.K F₀ (f₀.U ξ) z ≤ 0 :=
  fun _ ht => ((f₀.trial ξ hz).extended (f₀.trial _ (mirror hz)) _ ht).1

lemma slice (hz : ‖ξ‖ < d₀.s) :
    Slice a b η χ χ₀ B X ξ F₀ f₀.G (f₀.U ξ) (f₀.V ξ) (F₀).right :=
  (f₀.trial ξ hz).slice (f₀.extended hz)

lemma budget (hz : ‖ξ‖ < d₀.s) (ht : t ∈ triangle a (F₀).left (F₀).right) :
    Budget η ((F₀).dist a t) (bigDegree b η) ((F₀).rad b η t.re) d₀.K (f₀.U ξ t) :=
  (f₀.trial ξ hz).budget ht (f₀.extended hz _ ⟨ht,ht.2.1⟩)

lemma on_axis (hz : ‖ξ‖ < d₀.s) (hm : physicalCost d₀.ρ d₀.K ≤ M)
    (hs : s ∈ Icc (F₀).left (F₀).right) :
    JetBound (bigDegree b η) ((F₀).rad b η s) (M*Real.sqrt η) (f₀.U ξ s) := by
  have ht := axis f₀.board.shape.valid hs
  have hr : middle a F₀ d₀.ρ (s:ℂ) := by
    right
    rw [Complex.ofReal_im,abs_zero]
    linarith [d₀.cutoff.pos,(lt_min_iff.mp (lt_min_iff.mp d₀.cutoff.small).2).2]
  exact physical (f₀.budget hz ht) ((f₀.slice hz).sol.solution.short _ ht)
    d₀.cutoff.pos (far f₀.fit.size hr) hm

lemma zero (hz : ‖ξ‖ < d₀.s) (ht : t ∈ triangle a (F₀).left (F₀).right) (i : Channel) :
    pnorm (bigDegree b η) ((F₀).rad b η t.re)
      (bottom η (f₀.U ξ t) i - Modulated.forced a X ξ i) ≤
    zeroCost a b χ₀ d₀.ρ d₀.C d₀.K d₀.L d₀.H * Scalar.power (η/(F₀).dist a t) := by
  let e := f₀.trial ξ hz
  let e' := f₀.trial (conj ξ) (mirror hz)
  have hx := f₀.extended hz
  have hy := f₀.extended (mirror hz)
  have hp : Paired (e.scene hx) :=
    paired (h := e.scene hx) (k := e'.scene hy) (e'.ready hy)
      (Eq.refl X) rfl (Eq.refl (F₀).right) ((e.slice hx).symmetry (e'.slice hy))
  exact Prepared.global (h := e.scene hx) (z := t) (e.ready hx) hp ⟨ht,ht.2.1⟩ i

end Family

end Sweep
end DelayedHopf
