module

public import HopfSolutions.Proof.PersistPolynomial

/-! Uniform complex extension of the polynomial approximation and its trace on the real line. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Persist

open Logistic
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {d m n : ℕ} {V : Variations} {J : Covers}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {U : ℝ → Jet} {S : Finset ℤ} {ζ ξ : ℂ} {f g : ℂ → ℂ}

structure Seed (a : Data) (η : ℝ) (u : Trajectory) (X : Space) (s A : ℝ)
    (f : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ f
  size : ∀ z : ℂ, ‖z‖ ≤ (Fast.width η) → ‖f z‖ ≤ A
  variation : ∀ z : ℂ, ‖z‖ ≤ (Fast.width η) → ‖f z-f 0‖ ≤ A*(η^(1/4:ℝ))
  trace : ∀ z : ℝ, |z| ≤ (Fast.width η)/4 → ‖u s (X+(z:Space))-f z‖ ≤ A*η^20
  center : |‖f 0‖^2-(plateau a η)| ≤ A*(η^(3/2:ℝ))

def price (a : Data) (K M v : ℝ) :=
  1+|(2+Spin.cond a)|+2*|(Spin.cond a*Spin.boundCost a K M v)|+|2*(Spin.powerPrice a K M v)+4*(v⁻¹)^2|

lemma price_pos (a K M v) : 0 < price a K M v := by unfold price; positivity

lemma Late.seed (h : Late a b η χ u X V K M v s) (hl : 1 ≤ L η) :
    ∃ f, Seed a η u X s (price a K M v) f := by
  obtain ⟨x,T,rfl,ht,S,U,g,_,hw⟩ := h
  have he := g.input.small.1
  have hT : T ∈ Icc x T := ⟨g.start.2,le_rfl⟩
  have hr := g.input.mixed.radius
  obtain ⟨ha,hb,hc,hd⟩ : (2+Spin.cond a) ≤ price a K M v ∧ 2*(Spin.cond a*Spin.boundCost a K M v) ≤ price a K M v ∧
      1+(Spin.cond a*Spin.boundCost a K M v) ≤ price a K M v ∧ 2*(Spin.powerPrice a K M v)+4*(v⁻¹)^2 ≤ price a K M v := by
    unfold price
    constructor
    · linarith only [le_abs_self (2+Spin.cond a),abs_nonneg (Spin.cond a*Spin.boundCost a K M v),abs_nonneg (2*(Spin.powerPrice a K M v)+4*(v⁻¹)^2)]
    have hc := g.positive
    refine ⟨?_,?_,?_⟩ <;> linarith only [abs_nonneg (2+Spin.cond a),abs_nonneg (2*(Spin.powerPrice a K M v)+4*(v⁻¹)^2),
      hc,le_abs_self (Spin.cond a*Spin.boundCost a K M v),le_abs_self (2*(Spin.powerPrice a K M v)+4*(v⁻¹)^2)]
  refine ⟨poly (smallDegree η) (U T),poly_entire _ _,fun z hz => (poly_bound hr.le (g.size hT) hz).trans ha,
    fun z hz => ?_,fun z hz => ?_,?_⟩
  · apply (norm_sub_le_norm_sub_add_norm_sub _ ((Logistic.model a.p (plateau a η) χ (Amplify.origin a b η χ u X)) T) _).trans
    rw [norm_sub_rev ((Logistic.model a.p (plateau a η) χ (Amplify.origin a b η χ u X)) T)]
    apply (add_le_add (shift_bound g hz) (shift_bound g (by simpa using hr.le : ‖(0:ℂ)‖ ≤ (Fast.width η)))).trans
    linarith only [mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg he.le (1/4))]
  · have hp := Saturate.polynomial hr.le (g.run.kept T) g.mean
      (hz.trans (by linarith : (Fast.width η)/4 ≤ (Fast.width η))) (N a η) X
    apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    apply (add_le_add (hw T (g.shift hT) z hz) (hp.trans (modes g hl ht))).trans
    linarith only [mul_le_mul_of_nonneg_right hc (pow_pos he 20).le]
  rw [poly_center]
  exact (power g hl ht).trans (mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg he.le _))

end Persist
end DelayedHopf
