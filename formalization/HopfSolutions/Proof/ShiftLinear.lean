module

public import HopfSolutions.Proof.ShiftRows

/-! Spatial differentiation of the fast vector field and its linearization. -/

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

def variation (G₁ : Fast.System) (t : ℝ) (P Q : Jet) : Jet :=
  fun i n d => -G₁.heat i n * Q i n d +
    (G₁.lin t Q i n d + G₁.factor i*tangent P Q i n d)

lemma variation_sub (hp : Lines P) (hq : Lines Q) (hj : Lines J) (G₁ t) :
    variation G₁ t P (Q-J) = variation G₁ t P Q - variation G₁ t P J := by
  funext i n d
  simp only [variation,Fast.System.lin_sub,tangent_sub hq hp hj,Pi.sub_apply]
  ring

lemma variation_mul (hp : Lines P) (hq : Lines Q) (G₁ t) (c : ℂ) :
    variation G₁ t P (c • Q) = c • variation G₁ t P Q := by
  funext i n d
  simp only [variation,tangent_smul hp hq,Fast.System.lin,spatial,gradient,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma dy_rhs (hp : Lines P) (G₁ t) :
    dy (rhs G₁ t P) = variation G₁ t P (dy P) + dy G₁.feed := by
  funext i n d
  simp only [variation,← dy_cubic hp,rhs,Fast.System.load,Fast.System.react,
    Fast.System.lin,spatial,dy,gradient,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma edge_rhs (hp : Short m P) (G₁ t) :
    edge m (rhs G₁ t P) = edge m (extraLoad G₁ P) := by
  funext i n d
  by_cases hd : d = m
  · subst d
    simp [edge,dy,rhs,Fast.System.load,Fast.System.lin,extraLoad,spatial,gradient,
      hp i n (m+1) (by omega),hp i n (m+1+1) (by omega),hp i n (m+1+1+1) (by omega)]
  simp [edge,hd]

lemma dy_speed (hp : Lines (Y t)) (hs : Short m (Y t)) (hd : d ≤ m) (G₁ i n) :
    dy (speed G₁ m Y t) i n d =
      variation G₁ t (Y t) (dy (Y t)) i n d + dy G₁.feed i n d -
        edge m (extraLoad G₁ (Y t)) i n d := by
  have h := congrFun (congrFun (congrFun (truncate_dy m (rhs G₁ t (Y t))) i) n) d
  rw [dy_rhs hp,edge_rhs hs] at h
  simp only [truncate,ite_eq_left hd,Pi.sub_apply,Pi.add_apply] at h
  unfold speed
  linear_combination -h

def model (a : Data) (η χ : ℝ) (X : Space) (z ξ : ℂ) :=
  coefficients a η χ (z+Sweep.delta a η X ξ) (Modulated.supply a X ξ)

lemma model_rhs (a η χ X z ξ t P i n d) :
    rhs (model a η χ X z ξ) t P i n d =
      Modulated.rhs a η χ X ξ
        (Initial.sectionTime a η (z+Sweep.delta a η X ξ+η*t)) P i n d := by
  simp only [rhs,model,coefficients,Fast.System.load,Fast.System.lin,Fast.System.react,
    spatial,gradient,Growth.dx,diffusion,Modulated.rhs,Emission.drift₀,eps,
    Complex.ofReal_pow,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

end Shift
end DelayedHopf
