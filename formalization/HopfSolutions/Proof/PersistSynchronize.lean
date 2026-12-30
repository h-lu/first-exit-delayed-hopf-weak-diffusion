module

public import HopfSolutions.Proof.PersistNeighborhood

/-! A common slow time at which the entire neighborhood is past its threshold. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Persist

open Logistic
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {d m n : ℕ} {V : Variations} {J : Covers}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {U : ℝ → Jet} {S : Finset ℤ} {ζ ξ : ℂ} {f g : ℂ → ℂ}

def start (a : Data) (b : Setup) (η χ : ℝ) (u : Trajectory) (X : Space) (v C₅ : ℝ) :=
  (fromVertex a b η χ X) ((thresholdTime a b η χ u X v)+C₅*L η)

lemma shift (ha : a.Valid) (he : 0 < η) (hd : |gap a η Y-gap a η X| ≤ B*η)
    (b χ t) :
    ∃ T : ℝ, (fromVertex a b η χ Y) T = (fromVertex a b η χ X) t ∧ |T-t| ≤ B := by
  let T := Transfer.elapsed a b η χ (height a b η χ X t) Y
  have e : height a b η χ Y T = height a b η χ X t := height_elapsed he ..
  rw [height_eq ha he,height_eq ha he] at e
  refine ⟨T,(at_elapsed he ..).trans (from_height he ..),?_⟩
  rw [← mul_le_mul_iff_right₀ he,show η*|T-t| = |η| * |T-t| by rw [abs_of_pos he]]
  rw [← abs_mul,show η*(T-t) = -(gap a η Y-gap a η X) by linarith,abs_neg,mul_comm η]
  exact hd

lemma Neighbors.synchronized (q : Neighbors a b η χ u x V v B C M)
    (ha : a.Valid) (he : 0 < η) (hl : 1 ≤ L η) (hB : 0 < B)
    (hy : |y-x| ≤ η/2) (R : ℝ) :
    ∃ T : ℝ, fromVertex a b η χ y T = start a b η χ u x v (R+B+C) ∧
      R*L η ≤ T-thresholdTime a b η χ u y v ∧ T ≤ (R+2*B+2*C)*L η := by
  have ht := (q.control x (by simpa using (half_pos he).le)).2.2.1
  obtain ⟨_,hd,hv,_⟩ := q.control y hy
  obtain ⟨T,eq,hh⟩ := shift ha he hd b χ (thresholdTime a b η χ u x v+(R+B+C)*L η)
  have hb := le_mul_of_one_le_right hB.le hl
  exact ⟨T,eq,by linarith only [ht.pos,(abs_le.mp hh).1,hb,hv.bound],
    by linarith only [ht.bound,(abs_le.mp hh).2,hb]⟩

end Persist
end DelayedHopf
