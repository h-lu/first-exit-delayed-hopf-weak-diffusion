module

public import HopfSolutions.Proof.ShiftLinear

/-! Differentiation in the complex centre and the real fast time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Shift

open Tracks Spectral Passage Growth Dependence Recenter
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

variable {Y Z : ℝ → Jet} {T : ℝ} {π₀ : Channel → ℤ → ℂ}

open Fast
variable {G₁ : Fast.System} {k₁ : ℕ}

lemma shift_d (hd : HasDerivAt (Sweep.delta a η X) c ξ) (z : ℂ) (χ t i n) :
    HasDerivAt (fun w => (model a η χ X z w).shift t i n) ((η:ℂ)^3*c) ξ := by
  unfold model coefficients Emission.drift₀ Initial.sectionTime
  exact ((((((hd.const_add z).add_const _).const_mul _).const_add _).sub_const _).sub_const
    _).add_const _

lemma shift_t (a : Data) (η χ : ℝ) (X : Space) (z ξ : ℂ) (t i n) :
    HasDerivAt (fun s : ℝ => (model a η χ X z ξ).shift s i n) ((η:ℂ)^3*η) t := by
  have h : HasDerivAt (fun s : ℝ => (η:ℂ)*s) (η:ℂ) t := by
    simpa using (show HasDerivAt Complex.ofReal 1 t from Complex.ofRealCLM.hasDerivAt).const_mul (η:ℂ)
  unfold model coefficients Emission.drift₀ Initial.sectionTime
  exact (((((h.const_add _).const_mul _).const_add _).sub_const _).sub_const _).add_const _

lemma feed_d (ha : a.Valid) (hξ : ‖ξ‖ < a.σ/4) (η χ : ℝ) (X : Space) (z : ℂ) (i n d) :
    HasDerivAt (fun w => (model a η χ X z w).feed i n d)
      (dy (model a η χ X z ξ).feed i n d) ξ := by
  by_cases hn : n = 0
  · simp only [model,coefficients,ite_eq_left hn,dy,gradient]
    rw [mul_left_comm]
    exact (supply_d ha hξ X i d).const_mul _
  simp only [model,coefficients,ite_eq_right hn,dy,gradient,mul_zero]
  exact hasDerivAt_const ..

lemma rhs_d (ha : a.Valid) (hξ : ‖ξ‖ < a.σ/4) (hs : ξ ∈ S) (ho : IsOpen S)
    (he : HasDerivAt (Sweep.delta a η X) c ξ)
    (hu : Hol S U) (hr : 0 < r) (hb : ∀ w ∈ S, Fast.Budget m r A (U w))
    (χ : ℝ) (z : ℂ) (t i n d) :
    let G₁ := model a η χ X z ξ
    HasDerivAt (fun w => rhs (model a η χ X z w) t (U w) i n d)
      (variation G₁ t (U ξ) (dz U ξ) i n d + (η:ℂ)^3*c*U ξ i n d + dy G₁.feed i n d) ξ := by
  let F := model a η χ X z ξ
  have ht := hu.at_point ho hs i n
  have h₁ := (ht d).const_mul (-F.heat i n)
  have h₂ := (shift_d he z χ t i n).mul (ht d)
  have h₃ := ((ht (d+1)).const_mul ((d:ℂ)+1)).const_mul (F.first i n)
  have h₄ := (((ht (d+1+1)).const_mul (((d+1:ℕ):ℂ)+1)).const_mul ((d:ℂ)+1)).const_mul
    (F.second i n)
  have h₅ := (hu.cubic_d ho hs hr hb i n d).const_mul (F.factor i)
  have h₆ := feed_d ha hξ η χ X z i n d
  convert h₁.add (((h₂.add (h₃.add h₄)).add h₅).add h₆) using 1
  · rfl
  simp only [variation,Fast.System.lin,spatial,gradient,Pi.add_apply,Pi.smul_apply,smul_eq_mul,F]
  ring

lemma rhs_t (ht : t ∈ Icc 0 T) (hh : Rows (Icc 0 T) Y Z)
    (a : Data) (η χ : ℝ) (X : Space) (z ξ : ℂ) (i n d) :
    let G₁ := model a η χ X z ξ
    HasDerivWithinAt (fun s => rhs G₁ s (Y s) i n d)
      (variation G₁ t (Y t) (Z t) i n d + (η:ℂ)^3*η*Y t i n d) (Icc 0 T) t := by
  let F := model a η χ X z ξ
  have hv (k : ℕ) : HasDerivWithinAt (fun s => Y s i n k) (Z t i n k) (Icc 0 T) t :=
    (hh i k).deriv n t ht
  have h₁ := (hv d).const_mul (-F.heat i n)
  have h₂ := (shift_t a η χ X z ξ t i n).hasDerivWithinAt.mul (hv d)
  have h₃ := ((hv (d+1)).const_mul ((d:ℂ)+1)).const_mul (F.first i n)
  have h₄ := (((hv (d+1+1)).const_mul (((d+1:ℕ):ℂ)+1)).const_mul ((d:ℂ)+1)).const_mul
    (F.second i n)
  have h₅ := (hh.cubicD (convex_Icc ..) ht i n d).const_mul (F.factor i)
  convert h₁.add (((h₂.add (h₃.add h₄)).add h₅).add_const (F.feed i n d)) using 1
  · rfl
  simp only [variation,Fast.System.lin,spatial,gradient,Pi.add_apply,Pi.smul_apply,smul_eq_mul,F]
  ring

end Shift
end DelayedHopf
