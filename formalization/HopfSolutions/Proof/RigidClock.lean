module

public import HopfSolutions.Proof.RigidFlux

/-! Eliminating the clock from the local phase condition, including equal intensities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Rigidity

open Theta
open Complex (I)

variable {a : Data} {τ b z c w : ℂ} {x y p ξ α : ℝ}
variable {f g P Q C T : ℂ → ℂ} {N : ℕ → ℤ} {Z : ℕ → ℂ} {D : ℕ → ℝ}

structure Clocked (a : Data) (P Q C T : ℂ → ℂ) (x : ℝ) : Prop where
  live : Live P Q C x
  an : AnalyticAt ℂ T x
  slit : 2*a.M*T x ∈ Complex.slitPlane
  realPair : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ P x = A ∧ Q x = B ∧ T x = blowup A B

namespace Clocked
variable (h : Clocked a P Q C T x)
include h

lemma positive : T x ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero h.slit)

lemma equation : Complex.exp (Theta.value (T x) (P x) (Q x)) = P x / Q x := by
  obtain ⟨A,B,hA,hB,h₁,h₂,h₃⟩ := h.realPair
  rw [h₁,h₂,h₃]
  exact exp_id hA hB

lemma equal (he : P x = Q x) : T x * P x = (1:ℂ)/6 := by
  obtain ⟨A,B,hA,hB,h₁,h₂,h₃⟩ := h.realPair
  have hAB := Complex.ofReal_injective (h₁.symm.trans (he.trans h₂))
  rw [h₁,h₃,← hAB,Slit.equal_clock hA]
  have hne := Complex.ofReal_ne_zero.mpr hA.ne'
  push_cast
  field_simp

lemma impossible (he : Complex.exp (R (P x) (Q x)) = P x / Q x) : P x = Q x := by
  obtain ⟨A,B,hA,hB,h₁,h₂,-⟩ := h.realPair
  rw [h₁,h₂] at he ⊢
  rw [exp_impossible hA hB he]

end Clocked

def Traces (a : Data) (P Q C T : ℂ → ℂ) (x : ℝ) : Prop :=
  Clocked a P Q C T x ∧ logDeriv T x = flux a.p P Q C x

lemma trace_equation (e : Entire P Q C) (h : ∀ᶠ y in 𝓝 x, Traces a P Q C T y)
    (hn : P x ≠ Q x) (hd : denom a.p P Q C x ≠ 0) :
    Complex.exp (exponent a.p P Q C x) = P x / Q x := by
  have hx := h.self_of_nhds
  have hm := derive_duration e hx.1.live hn hx.1.an hx.1.positive hx.2
    (h.mono fun _ hy => hy.1.equation)
  rw [exponent,hm,mul_div_cancel_right₀ _ hd]
  exact hx.1.equation

lemma traces_distinct (e : Entire P Q C) (h : ∀ᶠ y in 𝓝 x, Traces a P Q C T y)
    (hn : P x ≠ Q x) (hr : Return x P Q C Z N D) : False := by
  have hx := h.self_of_nhds
  have hn' : ∀ᶠ y : ℝ in 𝓝 x, P y ≠ Q y := by
    exact (((e.left.continuous.comp Complex.continuous_ofReal).continuousAt.tendsto).sub
      (e.right.continuous.comp Complex.continuous_ofReal).continuousAt.tendsto).eventually_ne
        (sub_ne_zero.mpr hn) |>.mono fun _ hu => fun he => hu (sub_eq_zero.mpr he)
  apply hr.not_identical e hx.1.live hn a.p
  filter_upwards [h.eventually_nhds,hn'.eventually_nhds] with y hy hny
  by_contra hd
  have hv : ∀ᶠ w : ℝ in 𝓝 y, denom a.p P Q C w ≠ 0 :=
    ((e.denom_an a.p hy.self_of_nhds.1.live hny.self_of_nhds).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).tendsto.eventually_ne hd
  apply hn
  apply hx.1.impossible
  apply hr.forced e hx.1.live hn hy.self_of_nhds.1.live hny.self_of_nhds hd
  filter_upwards [hy.eventually_nhds,hny,hv] with w hw hnw hdw using trace_equation e hw hnw hdw


lemma not_fixed (ha : a.Valid) (e : Entire P Q C)
    (h : ∀ᶠ y in 𝓝 x, Clocked a P Q C T y ∧ ∃ Z N D, Return y P Q C Z N D)
    (he : ∀ᶠ y : ℝ in 𝓝 x, Fixed a P Q C T c y) : False := by
  have hh : ∀ᶠ y in 𝓝 x, Traces a P Q C T y := by
    filter_upwards [h,he.eventually_nhds] with y hy hey
    exact ⟨hy.1,fixed_flux ha.p_pos e hy.1.live hy.1.an hy.1.slit hey⟩
  have hq : ∀ᶠ y : ℝ in 𝓝 x, P y = Q y := by
    filter_upwards [h,hh.eventually_nhds] with y hy ht
    obtain ⟨Z,N,D,hr⟩ := hy.2
    exact by_contra fun hn => traces_distinct e ht hn hr
  obtain ⟨Z,N,D,hr⟩ := h.self_of_nhds.2
  apply hr.no_equal e h.self_of_nhds.1.live a.p
  filter_upwards [hh.eventually_nhds,hq.eventually_nhds] with y hy hqy
  have hy' := hy.self_of_nhds
  exact fixed_diagonal e hy'.1.live hy'.1.an hy'.1.positive hy'.2
    ((hy.and hqy).mono fun _ hw => hw.1.1.equal hw.2)

end Rigidity
end DelayedHopf
