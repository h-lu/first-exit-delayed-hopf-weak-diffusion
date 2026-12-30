module

public import HopfSolutions.Proof.FastEnvironment

/-! A canonical small mixed solution, independent of the larger fixed ball used to test uniqueness. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Fast

open Tracks Passage Spectral
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s t T A M D : ℝ}
variable {z c : ℂ} {I : Set ℝ} {i : Channel} {X : Space} {m d : ℕ} {n : ℤ}
variable {J P Q : Jet} {U V W : ℝ → Jet} {p q : ℤ → ℝ}
variable {F : System}

def stable (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (P : Jet) :=
  (actual a b η χ X).solution (smallDegree η) (terminal η) P

def Validated (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (P : Jet) (B : ℝ) :=
  Mixed a b η χ X P b.ball (stable a b η χ X P) ∧
  ∀ U, Mixed a b η χ X P B U → EqOn U (stable a b η χ X P) (Icc 0 (terminal η))

lemma mixed_of_small (he : 0 < η)
    (h : Small (actual a b η χ X) (smallDegree η) (width η) (terminal η)
      K C M H (b.ball/2*√η) P) :
    Mixed a b η χ X P b.ball (stable a b η χ X P) := by
  apply mixed_iff.mpr
  refine ⟨fun t ht => ?_,h.solves⟩
  have hh := (h.path.budget t ht).jetBound (width_pos he).le
  rw [show 2*(b.ball/2*√η) = b.ball*√η by ring] at hh
  exact hh

lemma validated_of_small (he : 0 < η) (hb : b.ball ≤ B)
    (h : Small (actual a b η χ X) (smallDegree η) (width η) (terminal η)
      K C M H (b.ball/2*√η) P) (hs : Shrinks (terminal η) K C M (B*√η)) :
    Validated a b η χ X P B := by
  have h₁ := mixed_of_small he h
  refine ⟨h₁,fun U hu => ?_⟩
  exact h.unique hs (mixed_path he hu) ((mixed_path he h₁).le
    (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))) (mixed_iff.mp hu).2
      (mixed_iff.mp h₁).2

theorem validated (ha : a.Valid) (hc : 0 ≤ χ₀) (hb : 0 < b.ball)
    (hB : b.ball ≤ B) (hA : 8*A ≤ b.ball) (K : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ, |χ| ≤ χ₀ → ∀ X, |tip a b η χ X| ≤ K →
      ∀ P, Control (smallDegree η) (width η) freq P (A*√η) → Validated a b η χ X P B := by
  obtain ⟨D,_,hd⟩ := environment ha hc K
  have := ha.σ_pos
  filter_upwards [hd,mesh_one,width_zero.eventually (ge_mem_nhds (by positivity : 0 < a.σ/4)),
    force_eventually (heatCost a) (forcingCost a) (half_pos hb),
    shrink_eventually (heatCost a) (rateCost a D) (cubicCost χ₀) (b.ball/2),
    shrink_eventually (heatCost a) (rateCost a D) (cubicCost χ₀) B]
      with η he hm hw hf hs hs' χ hχ X hy P hp
  have hv := he.actual hy hχ ⟨width_pos he.small.1,hw⟩ hm
  refine validated_of_small he.small.1 hB ⟨hv,fun i => (hp i).le ?_,hf,hs⟩ hs'
  linarith only [mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg η)]

end Fast
end DelayedHopf
