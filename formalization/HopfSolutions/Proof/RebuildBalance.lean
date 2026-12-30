module

public import HopfSolutions.Proof.RebuildTime

/-! Exact coefficient balance on every projected degree. The time derivative correction is the only change of direction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Rebuild

open Growth Tracks Passage Spectral Wiener Cells

variable {a : Data} {b : Setup} {η χ r R Z x y t s A B C D K : ℝ}
variable {m d k : ℕ} {i : Channel} {n j : ℤ} {X : Space} {P Q : ℕ → ℂ}
variable {p q : ℤ → ℂ} {u v : Jet} {J W : ℂ → Jet} {z w : ℂ}
variable {N₀ : ℤ} {F G H : ℕ → ℤ → ℂ}
variable {c : Coeff} {χ₀ : ℝ} {T : Frame} {G₀ : Trace}

lemma jet_lines (hu : JetBound m r A u) (hr : 0 < r) : Lines u := by
  intro i d
  by_cases hd : d ≤ m
  · exact (control hr.le hu i).summed hr freq_one hd
  have he : line u i d = 0 := funext fun n => short_iff.mpr hu.1 i n d (not_le.mp hd)
  rw [he]
  exact summable_zero

lemma cube_lines (hu : Lines u) : Lines (cubic u) := by
  intro i d
  rw [Tracks.cubic_eq,line_triple hu hu hu]
  exact product_summed (hu i) (product_summed (hu i) (hu i.other)) d

lemma central_lines (a : Data) (X : Space) (d : ℕ) : Summable (central a X d) :=
  summable_of_ne_finset_zero (s := {0}) fun n hn => by simp_all [central]

lemma spaceD_twice (N₀ : ℤ) (F : ℕ → ℤ → ℂ) (d : ℕ) (n : ℤ) :
    spaceD N₀ (spaceD N₀ F) d n =
      -((n:ℂ)*N₀)^2 * F d n +
      (2*Complex.I*((n:ℂ)*N₀)*(d+1)*F (d+1) n +
        ((d:ℂ)+1)*(d+1+1)*F (d+2) n) := by
  simp only [spaceD,angle,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
  linear_combination ((n:ℂ)*N₀)^2*F d n*Complex.I_sq

def physical (a : Data) (η χ : ℝ) (X : Space) (s : ℝ) (u e : Jet) :=
  ((s:ℂ)-Complex.I) • line u .direct +
  ((eps η:ℂ)*(a.R-Complex.I*a.D)) • spaceD (N a η) (spaceD (N a η) (line u .direct)) +
  (-beta χ) • line (cubic u) .direct +
  ((η:ℂ)^2) • central a X +
  (η:ℂ) • line e .direct

lemma fast_physical (ha : a.Valid) (aη χ : ℝ) (X : Space) (s : ℝ) (u e : Jet) (d n) :
    physical a aη χ X s u e d n =
      fastRhs a aη χ X s u .direct n d + aη * e .direct n d := by
  simp only [physical,Pi.add_apply,Pi.smul_apply,smul_eq_mul,spaceD_twice,line,central,
    fastRhs,Channel.coeff,id_eq,diff_coeff ha]
  split_ifs <;> ring

lemma time_eq (ha : a.Valid) (he : 0 < η) (hd : d ≤ m) :
    ((η:ℂ) • line (realD a (params a η χ X m) J W t) .direct) d =
      physical a η χ X (slow a η t) (J t)
        (alongError a 1 (defect a (params a η χ X m) J W t)) d := by
  funext n
  rw [fast_physical ha,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,line,realD,direction_eq ha he hd
    Complex.one_re,Initial.section_real,mul_add,← mul_assoc,mul_one_div_cancel
      (Complex.ofReal_ne_zero.mpr he.ne'),one_mul]

end Rebuild
end DelayedHopf
