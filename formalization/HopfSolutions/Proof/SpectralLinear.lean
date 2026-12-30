module

public import HopfSolutions.Proof.SpectralReflection

/-! The exact linear Fourier equation in slow Taylor coordinates, including the cross derivative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spectral

open Tracks Cells Wiener

variable {a : Data} {η r s t b A B C D R L : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j n : ℤ} {m k d : ℕ} {w z : ℂ} {F : Trace}
variable {χ χ₀ : ℝ} {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}

lemma char_step (X : Space) (j : ℤ) (d : ℕ) :
    ((d:ℂ)+1) * charTaylor X j (d+1) = Complex.I*j * charTaylor X j d := by
  rw [charTaylor,charTaylor,Nat.factorial_succ,pow_succ]
  push_cast
  have h : (d:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  field_simp

lemma diff_coeff (ha : a.Valid) : (a.D:ℂ)*a.Λ = a.R-Complex.I*a.D := by
  rw [Data.Λ,mul_sub,show (a.D:ℂ)*a.p = a.R by exact_mod_cast ha.D_mul_p,mul_comm]

def diff (a : Data) (η : ℝ) : ℂ := a.D*a.Λ*eps η

def cross (a : Data) (η : ℝ) (n : ℤ) (d : ℕ) :=
  diff a η * (2 * Complex.I * ((n:ℂ)*N a η) * (d+1))

def second (a : Data) (η : ℝ) (d : ℕ) :=
  diff a η * ((d:ℂ)+1) * (d+1+1)

lemma expand (ha : a.Valid) (η : ℝ) (X : Space) (s : ℂ) (n j : ℤ) (d : ℕ) :
    (s-zeta a η (n*N a η+j))*charTaylor X j d =
      (s-Complex.I-diff a η*((n:ℂ)*N a η)^2)*charTaylor X j d +
      cross a η n d * charTaylor X j (d+1) + second a η d * charTaylor X j (d+2) := by
  have h := char_step X j (d+1)
  rw [Nat.cast_add,Nat.cast_one] at h
  rw [cross,second,mul_assoc _ _ (charTaylor _ _ (d+2)),h,ha.zeta_eq]
  unfold diff
  rw [diff_coeff ha,Int.cast_add,Int.cast_mul]
  have hu := char_step X j d
  linear_combination
    -(a.R-Complex.I*a.D)*(eps η:ℂ)*(2 * Complex.I * ((n:ℂ)*N a η)+Complex.I*j)*hu -
    (a.R-Complex.I*a.D)*(eps η:ℂ)*(2*((n:ℂ)*N a η)*j+(j:ℂ)^2)*charTaylor X j d*Complex.I_sq

lemma lift_flow (ha : a.Valid) (he : 0 < η) (χ : ℝ) (F : Trace) (z : ℂ)
    (X : Space) (d : ℕ) (n : ℤ) :
    (η:ℂ) * lift a η X (Section.flow a η χ F z) d n =
      (Initial.sectionTime a η z-Complex.I-diff a η*((n:ℂ)*N a η)^2)*lift a η X (F z) d n +
      cross a η n d * lift a η X (F z) (d+1) n +
      second a η d * lift a η X (F z) (d+2) n -
      beta χ * lift a η X (react F z) d n +
      (η:ℂ)^2 * lift a η X (src a) d n := by
  simp only [lift,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn : (η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  rw [Section.flow,Section.eqn,← mul_assoc,mul_div_cancel₀ _ hn,src]
  linear_combination F z (n*N a η+j) * expand ha η X (Initial.sectionTime a η z) n j d

end Spectral
end DelayedHopf
