module

public import HopfSolutions.Proof.RealSliceDomain

/-! A choice of exponential precision independent of the subsequent triangle and setup. -/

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

def Accuracy (a : Data) (χ₀ B : ℝ) :=
  ∀ b : Setup, ∀ {h₀ g₀ : ℝ} (d₀ : UniformData a χ₀ h₀ g₀),
    Uniform a χ₀ fun η χ u₀ => ∀ X, ∀ e : Analysis d₀ b B η χ X u₀,
      Agreement a b η χ X u₀ e.U

theorem accuracy (ha : a.Valid) (χ₀ : ℝ) : ∃ B : ℝ, 0 < B ∧ Accuracy a χ₀ B := by
  obtain ⟨K,H,hk,_,hs⟩ := LocalPDE.solutions ha χ₀
  let B := LocalPDE.reserve a χ₀ K
  refine ⟨B,zero_lt_one.trans_le (LocalPDE.reserve_large ha _ _),?_⟩
  intro b h₀ g₀ d₀
  filter_upwards [hs,room_at ha b,LocalPDE.tolerance B K H (Rebuild.gradCost a b)]
    with η hv hr ht χ hc u₀ hu X e
  exact e.agreement hk le_rfl hr (hv χ hc u₀ hu) ht

end Emission
end DelayedHopf
