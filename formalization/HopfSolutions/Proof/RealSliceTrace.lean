module

public import HopfSolutions.Proof.RealSliceSplit

/-! The chosen model on the real axis is the unshifted exact pair. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission.RealAxis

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

variable {E : Packet}

lemma patch (hs : Atlas.Size a b.h₀ ρ) (F : Frame) (x : ℝ) :
    F.patch a ρ x = .outer := by
  have hr := (lt_min_iff.mp (lt_min_iff.mp hs.small).2).2
  unfold Frame.patch
  split
  · rfl
  rename_i T _
  have h : ρ < ‖(T:ℂ) + Complex.I*a.Y - x‖ := by
    have hh := Complex.im_le_norm ((T:ℂ) + Complex.I*a.Y - x)
    simp at hh
    linarith [hs.pos]
  have g : ρ < ‖(T:ℂ) - Complex.I*a.Y - x‖ := by
    have hh := Complex.abs_im_le_norm ((T:ℂ) - Complex.I*a.Y - x)
    simp at hh
    linarith [hs.pos,le_abs_self a.Y]
  rw [if_neg (not_le.mpr h),if_neg (not_le.mpr g)]

lemma pair_real (ha : a.Valid) (hA : CarrierPair a η χ A)
    (hW : ContinuedFamily a η χ A W) (hm : ModelAt a η χ W v X x .outer E) :
    pairSum a η X E = fourier (N a η) X * A .plus x X + fourier (-N a η) X * A .minus x X := by
  have h (j : Side) : E .direct j 0 = A j x X := by
    rw [(hm.2 .direct j).2 0]
    simpa [model] using Edge.extended_real ha hA hW X j x
  rw [pairSum,h,h]

def cost (d₀ : UniformData a χ₀ h₀ g₀) (b : Setup) :=
  |ZeroMode.localCost a b χ₀ d₀.ρ d₀.C d₀.K d₀.L d₀.H| + 1

lemma cost_pos (d₀ : UniformData a χ₀ h₀ g₀) (b : Setup) : 0 < cost d₀ b := by
  unfold cost; positivity

lemma analysis_bound (e : Analysis d₀ b B η χ X u₀) (hA : CarrierPair a η χ e.run.A)
    (hx : x ∈ Icc (frame a b η χ X).left (frame a b η χ X).right) :
    let F := frame a b η χ X
    let s := fourier (N a η) X * e.run.A .plus x X + fourier (-N a η) X * e.run.A .minus x X
    ‖center a η X (e.U x) - Real.sqrt η • s‖ ≤
      η^2*d₀.K + Real.sqrt η*(cost d₀ b*η / Real.rpow (F.dist a x) (3/2)) := by
  have he := e.run.data.room.ep
  have ht := axis e.run.shape.valid hx
  have hb := e.run.budget ht (e.run.extended _ ⟨ht,ht.2.1⟩)
  have hf := (hb.even.smul ((η:ℂ)^2)).bound
  rw [Fast.even_scale he,norm_pow,Complex.norm_real,Real.norm_of_nonneg he.le] at hf
  have hc : ZeroMode.localCost a b χ₀ d₀.ρ d₀.C d₀.K d₀.L d₀.H ≤ cost d₀ b :=
    (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨_,hr,⟨E,hm,ho⟩,_⟩ := e.run.local_bounds hc _ ht
  rw [patch e.run.size] at hm
  dsimp only
  rw [← pair_real e.run.shape.valid hA e.run.continued hm]
  exact split_center he hr ho hf _ _

end Emission.RealAxis
end DelayedHopf
