module

public import HopfSolutions.Proof.ModSeed

/-! The translated time equation separates the same heat, first and second derivatives. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Modulated

open Tracks Cells Wiener Spectral
variable {a : Data} {η r s b A B C D R L χ χ₀ K : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j l n : ℤ} {m k d : ℕ} {w z t e : ℂ} {F : Trace}
variable {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}
def rhs (a : Data) (η χ : ℝ) (X : Space) (z s : ℂ) (U : Jet)
    (i : Channel) (n : ℤ) (d : ℕ) : ℂ :=
  let q := i.coeff (a.D * a.Λ) * eps η
  let w : ℂ := (n : ℂ) * N a η
  let l : ℂ := (d : ℂ) + 1
  (s - i.coeff Complex.I - q * w ^ 2) * U i n d +
    q * (2 * Complex.I * w * l * U i n (d + 1) + l * (l + 1) * U i n (d + 2)) -
    i.coeff (beta χ) * cubic U i n d +
    if n = 0 then (η : ℂ) ^ 2 * supply a X z i d else 0


lemma rhs_real (a : Data) (η χ : ℝ) (X : Space) (x : ℝ) (s : ℂ) (U : Jet) :
    rhs a η χ X x s U = fastRhs a η χ (X+(x:Space)) s U := by
  funext i n d
  simp only [rhs,supply_real,fastRhs]

lemma rhs_rev (a : Data) (η χ : ℝ) (X : Space) (z s : ℂ) (u : Jet) :
    rhs a η χ X z s (rev u) = rev (rhs a η χ X (conj z) (conj s) u) := by
  funext i n d
  simp only [rhs,rev_cubic,rev,map_add,map_mul,map_sub,map_pow,map_neg,map_one,
    Complex.conj_ofReal,Complex.conj_ofNat,Complex.conj_I,Int.cast_neg,map_intCast,
    Complex.conj_natCast,coeff_conj,starRingEnd_self_apply,neg_eq_zero]
  split_ifs <;> simp [supply_rev]

def difference (a : Data) (η χ : ℝ) (X : Space) (z : ℂ) (m : ℕ) (F : Trace) (t : ℂ) :=
  (η:ℂ) • seed a η X z m (Section.flow a η χ F) t -
    rhs a η χ X z (Initial.sectionTime a η t) (seed a η X z m F t)

lemma reflection (a : Data) (η χ : ℝ) (X : Space) (z : ℂ) (m : ℕ) (F : Trace) (t : ℂ) :
    difference a η χ X z m F t = rev (difference a η χ X (conj z) m F (conj t)) := by
  unfold difference
  rw [seed_sym,seed_sym a η X z m F,rhs_rev]
  funext i n d
  simp [Initial.sectionTime,rev]

lemma lift_flow (ha : a.Valid) (he : 0 < η) (χ : ℝ) (F : Trace) (z t : ℂ)
    (X : Space) (d : ℕ) (n : ℤ) :
    (η:ℂ) * lift a η X (twist a η z (Section.flow a η χ F t)) d n =
      (Initial.sectionTime a η t-Complex.I-diff a η*((n:ℂ)*N a η)^2)*lift a η X (twist a η z (F t)) d n +
      cross a η n d * lift a η X (twist a η z (F t)) (d+1) n +
      second a η d * lift a η X (twist a η z (F t)) (d+2) n -
      beta χ * lift a η X (twist a η z (react F t)) d n +
      (η:ℂ)^2 * lift a η X (twist a η z (src a)) d n := by
  simp only [lift,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn : (η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  simp only [twist,Section.flow,Section.eqn,src]
  rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hn]
  linear_combination F t (n*N a η+j) * phase z (off a η (n*N a η+j)) * expand ha η X (Initial.sectionTime a η t) n j d

end Modulated
end DelayedHopf
