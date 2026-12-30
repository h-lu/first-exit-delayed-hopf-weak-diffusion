module

public import HopfSolutions.Proof.SweepClock

/-! Exact coefficient drift and the symmetry between the two displaced characteristic systems. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Tracks Cells Passage Spectral Modulated
variable {a : Data} {b : Setup} {η r s c A B C D R L χ χ₀ K κ ρ Y w x y M : ℝ}
variable {X : Space} {i : Channel} {j : Side} {n : ℤ} {m k d : ℕ} {z t e ξ : ℂ}
variable {U V G H : ℂ → Jet} {F : Trace} {F₀ : Frame} {J : Jet} {S : Set ℂ}
variable {P : DiskFlow.Pair} {u : Trajectory} {A₀ : Waves} {W : Space → Factors} {v : Quad}
lemma plain_exact (he : 0 < η) (hd : d ≤ m) (χ : ℝ) (X : Space) (ξ : ℂ) (G : ℂ → Jet)
    (z : ℂ) (u : Jet) (i n) :
    ((param a η χ X ξ m).plain G).rhsTotal z u i n d =
      velocity a i n / η * Modulated.rhs a η χ X ξ (Initial.sectionTime a η (z+delta a η X ξ)) u i n d := by
  have h : (η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  simp only [Problem.rhsTotal,Coeff.plain,Coeff.load,truncate,Coeff.mix,Coeff.diag,
    param,params,diffusion,Modulated.rhs,Initial.sectionTime,eps,Complex.ofReal_pow,ite_eq_left hd]
  by_cases hn : n = 0
  · subst n
    simp only [Int.cast_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      mul_zero,ite_true]
    field_simp; ring
  simp only [velocity,ite_eq_right hn]
  field_simp; ring

lemma load_conj (a : Data) (η χ : ℝ) (X : Space) (ξ : ℂ) (m : ℕ) (z : ℂ) (u : Jet) :
    (param a η χ X ξ m).load z (rev u) = rev ((param a η χ X (conj ξ) m).load (conj z) u) := by
  funext i n d
  by_cases hd : d ≤ m
  · simp only [Coeff.load,param,params,Coeff.mix,Coeff.diag,diffusion,truncate,ite_eq_left hd,
      rev_cubic,rev,map_add,map_mul,map_div₀,map_sub,map_pow,map_neg,map_one,
      Complex.conj_ofReal,Complex.conj_ofNat,Complex.conj_I,Int.cast_neg,map_intCast,
      Complex.conj_natCast,coeff_conj,starRingEnd_self_apply,← velocity_conj,neg_eq_zero,delta_flip,supply_rev]
    by_cases hn : n = 0
    · subst n
      have h0 := velocity_conj a i 0
      rw [neg_zero] at h0
      simp [coeff_conj,← h0,supply_rev]
    simp [hn]
  simp [param,params,Coeff.load,rev,truncate,hd]

end Sweep
end DelayedHopf
