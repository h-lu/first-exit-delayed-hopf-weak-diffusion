module

public import HopfSolutions.Proof.RecenterEntry

/-! Center derivative of the characteristic equation with the moving time argument. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Recenter

open Tracks Spectral Passage Growth Dependence
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

open Modulated Sweep

def supplyD (a : Data) (η : ℝ) (X : Space) (ξ : ℂ) (i : Channel) (n : ℤ) (d : ℕ) :=
  if n = 0 then velocity a i 0 * η * gradient (supply a X ξ i) d else 0

lemma drift_d (ha : a.Valid) (hξ : ‖ξ‖ < a.σ/4) (hs : ξ ∈ S) (ho : IsOpen S)
    (he : HasDerivAt (delta a η X) c ξ)
    (hu : Hol S U) (hr : 0 < r) (hb : ∀ w ∈ S, Fast.Budget m r A (U w))
    (hd : d ≤ m) (χ : ℝ) (z : ℂ) (i n) :
    HasDerivAt (fun w => drift (param a η χ X w m) z (U w) i n d)
      (linear (param a η χ X ξ m) z (U ξ) (dz U ξ) i n d +
        c * (param a η χ X ξ m).timePart (U ξ) i n d + supplyD a η X ξ i n d) ξ := by
  let b₀ := params a η χ X m
  have ht := hu.at_point ho hs i n
  have h₁ := (ht d).const_mul (-b₀.heat i n)
  have h₂ : HasDerivAt (fun w => (param a η χ X w m).diag z i n) (b₀.time i n*c) ξ :=
    (((he.const_mul (b₀.time i n)).const_add (b₀.value i n)).add_const (b₀.time i n*z))
  have h₃ : HasDerivAt (fun w => if n = 0 then (param a η χ X w m).feed i d else 0)
      (supplyD a η X ξ i n d) ξ := by
    by_cases hn : n = 0
    · simp only [supplyD,ite_eq_left hn]
      exact (supply_d ha hξ X i d).const_mul _
    simp only [supplyD,ite_eq_right hn]
    exact hasDerivAt_const ..
  have h₄ := (((((h₂.mul (ht d)).add ((ht (d+1)).const_mul (b₀.first i n d))).add
    ((ht (d+2)).const_mul (b₀.second i n d))).add ((hu.cubic_d ho hs hr hb i n d).const_mul
      (b₀.cub i n))).add h₃)
  have hx (w : ℂ) : (param a η χ X w m).m = m := rfl
  simp only [drift,linear,Coeff.load,Coeff.variation,Coeff.timePart,truncate,hx,
    ite_eq_left hd,Coeff.mix]
  convert h₁.add h₄ using 1 <;> first | rfl | (dsimp only [param,b₀]; ring)

end Recenter
end DelayedHopf
