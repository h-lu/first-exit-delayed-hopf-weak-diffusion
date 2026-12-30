module

public import HopfSolutions.Proof.RecenterDrift

/-! Explicit boundary term for the moving-parameter commutator. -/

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

open Sweep Modulated

def top (a : Data) (η χ : ℝ) (X : Space) (ξ : ℂ) (m : ℕ) (P : Jet) :=
  rim m (fun i n d => (params a η χ X m).cub i n * dy (cubic P) i n d +
    supplyD a η X ξ i n d)

lemma derivative_shift (h : Lines P) (hd : d ≤ m) (hp : Short m P)
    (a : Data) (η χ : ℝ) (X : Space) (ξ z : ℂ) (i n) :
    let b₀ := param a η χ X ξ m
    dy (drift b₀ z P) i n d =
      linear b₀ z P (dy P) i n d + supplyD a η X ξ i n d - top a η χ X ξ m P i n d := by
  dsimp only
  simp only [linear,Coeff.variation,truncate,show (param a η χ X ξ m).m = m from rfl,
    ite_eq_left hd,Coeff.mix,← dy_cubic h]
  rcases hd.eq_or_lt with he|he
  · subst d
    have hp' (k) (hk : m < k) : P i n k = 0 := hp i n k hk
    have hh : drift (param a η χ X ξ m) z P i n (m+1) = 0 := by
      rw [drift,Coeff.load,truncate,ite_eq_right (show ¬ m+1 ≤ (param a η χ X ξ m).m from Nat.not_succ_le_self m),
        hp' _ (by omega),mul_zero,add_zero]
    rw [dy,gradient,hh]
    simp only [dy,gradient,param,params,top,rim,
      ite_true,hp' (m+1) (by omega),hp' (m+1+1) (by omega),
      hp' (m+2+1) (by omega)]
    ring
  have hv : d+1 ≤ m := he
  simp only [dy,drift,Coeff.load,gradient,truncate,Coeff.mix,param,params,
    top,rim,hv,ite_true,ite_eq_right he.ne,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    supplyD]
  split_ifs <;> ring

lemma identity (hu : Lines (U ξ)) (hh : Lines (dz U ξ)) (hv : Lines V)
    (hd : d ≤ m) (hp : Short m (U ξ))
    (a : Data) (η χ : ℝ) (X : Space) (c z : ℂ) (i n) :
    let b₀ := param a η χ X ξ m
    linear b₀ z (U ξ) (dz U ξ) i n d + c*b₀.timePart (U ξ) i n d + supplyD a η X ξ i n d -
      dy (drift b₀ z (U ξ)) i n d -
      (-Complex.I*c)*(linear b₀ z (U ξ) V i n d+Complex.I*b₀.timePart (U ξ) i n d) =
      linear b₀ z (U ξ) (remainder c U ξ V) i n d + top a η χ X ξ m (U ξ) i n d := by
  dsimp only
  rw [derivative_shift hu hd hp,remainder,linear_sub _ _ hu (hh.sub (dy_lines hu)) (hv.smul _),
    linear_sub _ _ hu hh (dy_lines hu),linear_smul _ _ _ hu hv]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination c*(param a η χ X ξ m).timePart (U ξ) i n d*Complex.I_sq

end Recenter
end DelayedHopf
