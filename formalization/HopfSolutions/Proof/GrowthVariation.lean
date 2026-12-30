module

public import HopfSolutions.Proof.GrowthTangent

/-! Fixed common-velocity sums for the linearized system on any unmodified backward region. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Growth

open Tracks Passage Spectral

variable {x y t s r a' b' c A B C D L M : ℝ} {I : Set ℝ} {f g ρ : ℝ → ℝ}
variable {u : ℝ → ℂ} {z v w : ℂ} {m k d : ℕ} {i : Channel} {n : ℤ}
variable {P Q H : ℕ → ℂ} {U V : ℝ → ℕ → ℂ} {u₀ v₀ w₀ : Jet}
variable {a : Data} {b : Setup} {η χ χ₀ : ℝ} {X : Space} {F : Frame}
variable {S : Set ℂ} {J W : ℂ → Jet} {T : Finset ℤ} {p : ℤ → ℝ}

def part (m : ℕ) (r : ℝ) (p : ℤ → ℝ) (T : Finset ℤ) (u : Jet) (i : Channel) :=
  ∑ n ∈ T, p n * pnorm m r (u i n)

lemma part_le (hr : 0 ≤ r) (hw : ∀ n, p n ≤ freq n)
    (hu : JetBound m r A u₀) (T i) : part m r p T u₀ i ≤ A := by
  apply le_trans _ (control hr hu i T)
  exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (hw n) (pnorm_nn hr _ _)

structure Variation (a : Data) (b : Setup) (η χ χ₀ : ℝ) (X : Space) (F : Frame)
    (S : Set ℂ) (J W : ℂ → Jet) : Prop where
  room : Room a b η
  back : Back a F.left F.right S
  phase : |χ| ≤ χ₀
  time : ∀ z ∈ S, ‖Initial.sectionTime a η z‖ ≤ 2
  good : Good S J
  small : ∀ z ∈ S, JetBound (bigDegree b η) (F.rad b η z.re) 1 (J z)
  var : Good S W
  short : ∀ z ∈ S, Short (bigDegree b η) (W z)
  eqn : ∀ z ∈ S, ∀ t ∈ Icc F.left z.re, ∀ i n d, let v := velocity a i n
    let l := along z v
    HasDerivWithinAt (fun s => W (l s) i n d)
      (linear (params a η χ X (bigDegree b η)) (l t) (J (l t)) (W (l t)) i n d)
      (Icc F.left z.re) t

namespace Variation
variable (h : Variation a b η χ χ₀ X F S J W)
include h

lemma at_radius (hz : z ∈ S) : 0 < F.rad b η z.re :=
  h.room.radius_pos F (h.back.sub hz).2.1

lemma along_radius (hz : z ∈ S) (ht : t ∈ Icc F.left z.re) : 0 < F.rad b η t :=
  h.room.radius_pos F (ht.2.trans (h.back.sub hz).2.1)

lemma along_row (hz : z ∈ S) (ht : t ∈ Icc F.left z.re)
    (hv : velocity a i n = v) :
    Support (fun s => pnorm (bigDegree b η) (F.rad b η s) (W (along z v s) i n))
      (Icc F.left z.re) t
      (6/η * pnorm (bigDegree b η) (F.rad b η t) (W (along z v t) i n) +
        (4*(1+χ₀))/η * pnorm (bigDegree b η) (F.rad b η t)
          (tangent (J (along z v t)) (W (along z v t)) i n)) := by
  subst v
  let l := along z (velocity a i n)
  let m := bigDegree b η
  let Q := tangent (J (l t)) (W (l t)) i n
  have hx := h.back.stays hz (velocity_slope h.room.valid i n) ht
  have h₁ := h.along_radius hz ht
  have hh (d) (_hd : d ≤ m) := h.eqn z hz t ht i n d
  apply (compare_row (U := fun s => W (l s) i n) (P := (params a η χ X m).cub i n • Q)
    (z := l t) (i := i) (n := n) (χ := χ) (X := X) h.room ht
    (fun s hs => hs.2.trans (h.back.sub hz).2.1)
    (h.short _ hx i n) (fun d hd => by
      have hu := hh d hd
      dsimp only at hu
      rw [linear_split hd] at hu
      exact hu)).le
  rw [pnorm_scale]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (rate_bound h.room (h.time _ hx) ..) (pnorm_nn h₁.le _ _))
    (mul_le_mul_of_nonneg_right (cub_bound h.room.valid h.room.ep h.phase ..) (pnorm_nn h₁.le _ _))

lemma part_cont (hz : z ∈ S) (hv : Slope a v) (p T i) :
    ContinuousOn (fun s => part (bigDegree b η) (F.rad b η s) p T (W (along z v s)) i)
      (Icc F.left z.re) := by
  apply continuousOn_finsetSum
  intro n _
  exact continuousOn_const.mul (pnorm_cont _ (rad_cont ..).continuousOn
    fun d _ => (h.var.cont i n d).comp (by unfold along; fun_prop) (fun _ ht => h.back.stays hz hv ht))

end Variation


namespace Variation
variable (h : Variation a b η χ χ₀ X F S J W)
include h

lemma part_support (hz : z ∈ S) (ht : t ∈ Icc F.left z.re)
    (hv : ∀ n ∈ T, velocity a i n = v) (hp : ∀ n, 1 ≤ p n) :
    Support (fun s => part (bigDegree b η) (F.rad b η s) p T (W (along z v s)) i)
      (Icc F.left z.re) t
      (6/η * part (bigDegree b η) (F.rad b η t) p T (W (along z v t)) i +
        (4*(1+χ₀))/η * part (bigDegree b η) (F.rad b η t) p T
          (tangent (J (along z v t)) (W (along z v t))) i) := by
  unfold part
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Support.sum
  intro n hn
  exact ((h.along_row hz ht (hv n hn)).const_mul (zero_le_one.trans (hp n))).le
    (le_of_eq (by ring))

lemma tangent_part (hz : z ∈ S) (hL : 1 ≤ L)
    (hb : Control (bigDegree b η) (F.rad b η z.re) (cap L) (W z) B) (T i) :
    part (bigDegree b η) (F.rad b η z.re) (cap L) T (tangent (J z) (W z)) i ≤ 3*B := by
  have hp := h.at_radius hz
  exact (tangent_est (h.good.lines hz) (h.var.lines hz) hp hL
    (control hp.le (h.small z hz)) hb i T).trans_eq (by ring)
end Variation

end Growth
end DelayedHopf
