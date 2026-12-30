module

public import HopfSolutions.Proof.TrackWeak

/-! Recovery of the unmodified integral equations on any initial piece with the first-moment bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Tracks

open Passage Cells

variable {a : Data} {x y s r k c L M C D : ℝ} {v q z : ℂ} {f g : ℂ → ℂ}
variable {i : Channel} {n : ℤ} {d m : ℕ} {u w : Jet} {U V : ℂ → Jet} {S : Set ℂ}
variable {P : Problem}
variable {η χ A E : ℝ} {X : Space} {F : Trace}
variable {b : Coeff} {K : ℝ}
variable {G H : ℂ → Jet} {t : ℝ}

def slab (a : Data) (x y t : ℝ) := {z ∈ triangle a x y | z.re ≤ t}

lemma slab_sub (a : Data) (x y t : ℝ) : slab a x y t ⊆ triangle a x y := fun _ h => h.1

lemma backward (hv : Slope a v) (hz : z ∈ slab a x y t)
    (hr : r ∈ Icc x z.re) : along z v r ∈ slab a x y t :=
  ⟨hv.back hz.1 hr,by rw [hv.re]; exact hr.2.trans hz.2⟩

lemma slab_full (a : Data) (x y : ℝ) : slab a x y y = triangle a x y :=
  Subset.antisymm (slab_sub ..) (fun _ hz => ⟨hz,hz.2.1⟩)

lemma drive_congr (hv : Slope a v) (hz : z ∈ slab a x y t)
    (he : EqOn f g (slab a x y t)) (q : ℂ) : drive x v q f z = drive x v q g z := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hz.1.1]
  intro r hr
  exact congrArg (kernel q z.re r * ·) (he (backward hv hz hr))

lemma out_zero (v q z : ℂ) (x : ℝ) : out x v q 0 0 z = 0 := by simp [out,drive,loadTerm]

lemma fixed_decay (hv : Slope a v) (hz : z ∈ slab a x y t)
    (hC : 0 < c) (hq : c*freq n^2 ≤ q.re) (hD : 0 ≤ D)
    (hf : ∀ z ∈ slab a x y t, ‖f z‖ ≤ D) (hg : ‖g (along z v x)‖ ≤ A*sqTail n) :
    ‖out x v q g f z‖ ≤ (A+D/c)*sqTail n := by
  have hq' := (mul_pos hC (sq_pos_of_pos (freq_pos n))).le.trans hq
  have ht := sqTail_pos n
  rw [out,add_mul]
  apply (norm_add_le ..).trans
  apply add_le_add
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (kernel_bound hq' hz.1.1)).trans hg
  apply drive_fixed hv hz.1 (by positivity)
  intro r hr
  apply (hf _ (backward hv hz hr)).trans
  have h : D = D/c*sqTail n*(c*freq n^2) := by
    rw [show D/c*sqTail n*(c*freq n^2) = D/c*c*(freq n^2*sqTail n) by ring,
      freq_tail,div_mul_cancel₀ _ hC.ne',mul_one]
  exact h.le.trans (mul_le_mul_of_nonneg_left hq (by positivity))

def amount (K D : ℝ) (m : ℕ) := 3*K*D+K*(((m:ℝ)+1)^2*D^3)+K
lemma amount_pos (hp : 0 < K) (hd : 0 ≤ D) (m : ℕ) : 0 < amount K D m := by
  unfold amount; positivity

lemma Size.weak_load (h : Size a x y b c K) (hz : z ∈ triangle a x y)
    (hu : Weak u D) (i n d) : ‖b.load z u i n d‖ ≤ amount K D b.m := by
  have hk := h.pos
  by_cases hd : d ≤ b.m
  · rw [Coeff.load,truncate,ite_eq_left hd,Coeff.mix]
    have hh := bound_three
      ((norm_mul ..).le.trans (mul_le_mul (h.diag z hz i n) (hu.coord i n d) (norm_nonneg _) hk.le))
      ((norm_mul ..).le.trans ((mul_le_mul_of_nonneg_right (h.first i n d hd)
        (norm_nonneg (u i n (d+1)))).trans (show K*freq n*‖u i n (d+1)‖ ≤ K*D by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hu.point i n (d+1)) hk.le)))
      ((norm_mul ..).le.trans (mul_le_mul (h.second i n d hd) (hu.coord i n (d+2))
        (norm_nonneg _) hk.le))
    apply (norm_add_le ..).trans
    apply add_le_add
    · exact (norm_add_le ..).trans (add_le_add (hh.trans_eq (by ring))
        ((norm_mul ..).le.trans (mul_le_mul (h.cub i n) (hu.cubic hd i n) (norm_nonneg _) hk.le)))
    split
    · exact h.feed i d hd
    simpa using hk.le
  rw [Coeff.load,truncate,ite_eq_right hd,norm_zero]
  exact (amount_pos hk hu.nn _).le

end Tracks
end DelayedHopf
