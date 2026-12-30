module

public import HopfSolutions.Proof.ZeroGlobal

/-! Propagation with the full initial weight retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ReturnMap

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part
open ZeroMode ZeroMode.Estimates ZeroMode.Scalar

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}

open Radial
variable {Z : ℝ → ℂ} {l : ℝ → ℝ}

def expand (χ₀ K : ℝ) := Real.exp (2*(K*18+χ₀*4))

lemma propagate (h : Inequality η χ χ₀ K M c Z l (Icc x y)) (hxy : x ≤ y)
    (hδ : 0 < δ) (hl : ∀ s ∈ Icc x y, δ ≤ ‖Z s‖) :
    l y*power ‖Z y‖ ≤ (l x*power ‖Z x‖ + M*η*(16*scale3 δ))*expand χ₀ K := by
  have hd (s) (hs : s ∈ Icc x y) := h.deriv s hs
  have h₁ := left_mem_Icc.mpr hxy
  have h₂ := right_mem_Icc.mpr hxy
  have hc : ContinuousOn (weighted η M δ c Z l) (Icc x y) := by
    refine (h.cont.mul ?_).add (continuousOn_const.mul ?_)
    · exact fun s hs => (power_D (hd s hs) (h.range s hs).rp).continuousAt.continuousWithinAt
    intro s hs
    obtain ⟨_,ha,_⟩ := allowance_D (hd s hs) h.lower hδ (hl s hs)
    exact ha.continuousAt.continuousWithinAt
  have hh := integrate hxy hc (fun s hs => h.step hs hδ (hl s hs))
  have he := (h.range x h₁).ep
  have hg := mul_nonneg h.fee he.le
  have ha := allowance_bounds h.cap hδ (hl x h₁)
  have hv := (abs_nonneg _).trans h.phase
  have hp : clock K χ₀ η c (Z y) - clock K χ₀ η c (Z x) ≤ 2*(K*18+χ₀*4) := by
    linarith only [(abs_le.mp (clock_abs (h.range x h₁) h.cap h.rate hv)).1,
      (abs_le.mp (clock_abs (h.range y h₂) h.cap h.rate hv)).2]
  have hy : l y*power ‖Z y‖ ≤ weighted η M δ c Z l y :=
    le_add_of_nonneg_right (mul_nonneg hg (allowance_bounds h.cap hδ (hl y h₂)).1)
  have hu : weighted η M δ c Z l x ≤ l x*power ‖Z x‖ + M*η*(16*scale3 δ) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left ha.2 hg)
  have hn : 0 ≤ weighted η M δ c Z l x :=
    add_nonneg (mul_nonneg (h.nn x h₁) (power_pos (h.range x h₁).rp).le) (mul_nonneg hg ha.1)
  exact (hy.trans hh).trans (mul_le_mul hu (Real.exp_le_exp.mpr hp)
    (Real.exp_pos _).le (hn.trans hu))

end ReturnMap
end DelayedHopf
