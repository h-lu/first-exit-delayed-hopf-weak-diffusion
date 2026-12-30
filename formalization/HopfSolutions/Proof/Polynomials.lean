module

public import HopfSolutions.Proof.BandIndices

/-! Finite frequency windows and recombination in the original spatial variable. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band
variable {a : Data} {C : ℝ}


abbrev Pair := Side → Space → ℂ

def poly (I : Finset ℤ) (c : ℤ → ℂ) (X : Space) := ∑ j ∈ I, c j * fourier j X

def pair (a : Data) (η : ℝ) (c : ℤ → ℂ) : Pair :=
  fun i => poly (offsets a η) (fun n => c (i.sign * N a η + n))

def join (n : ℤ) (A : Pair) (X : Space) :=
  fourier n X * A .plus X + fourier (-n) X * A .minus X

def indices (a : Data) (η : ℝ) : Finset ℤ :=
  (offsets a η).image (N a η + ·) ∪ (offsets a η).image (-N a η + ·)

def restrict (I : Finset ℤ) (c : ℤ → ℂ) (j : ℤ) : ℂ := if j ∈ I then c j else 0

lemma poly_cont (I : Finset ℤ) (c : ℤ → ℂ) : Continuous (poly I c) :=
  continuous_finsetSum I fun i _ => continuous_const.mul (fourier i).continuous

lemma join_cont {A : Pair} (n : ℤ) (h : ∀ i, Continuous (A i)) : Continuous (join n A) :=
  ((fourier n).continuous.mul (h _)).add ((fourier (-n)).continuous.mul (h _))

lemma pair_cont (a : Data) (η : ℝ) (c : ℤ → ℂ) (i : Side) :
    Continuous (pair a η c i) := poly_cont _ _

lemma incident_pair (a : Data) (η t : ℝ) :
    incident a η t = pair a η (incidentCoeff a η (slow a η t)) := rfl

lemma poly_hasSum (I : Finset ℤ) (c : ℤ → ℂ) (X : Space) :
    HasSum (fun j => restrict I c j * fourier j X) (poly I c X) := by
  have h : ∀ j ∉ I, restrict I c j * fourier j X = 0 := by
    intro j hj; simp [restrict,hj]
  convert (hasSum_sum_of_ne_finset_zero h : HasSum _ _) using 1
  exact Finset.sum_congr rfl fun i hi => by simp [restrict,hi]

lemma sum_indices {M : Type*} [AddCommMonoid M] (a : Data) (η : ℝ) (f : ℤ → M) :
    ∑ j ∈ indices a η, f j =
    (∑ i ∈ offsets a η, f (N a η + i)) + ∑ i ∈ offsets a η, f (-N a η + i) := by
  have hd : Disjoint ((offsets a η).image (N a η + ·))
      ((offsets a η).image (-N a η + ·)) := by
    rw [Finset.disjoint_left]
    intro j hj hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨m,hm,he⟩ := Finset.mem_image.mp hk
    have := neg_offset hm
    have := pos_offset hi
    omega
  rw [indices,Finset.sum_union hd,
    Finset.sum_image (fun _ _ _ _ h => add_left_cancel h),
    Finset.sum_image (fun _ _ _ _ h => add_left_cancel h)]

lemma join_pair (a : Data) (η : ℝ) (c : ℤ → ℂ) :
    join (N a η) (pair a η c) = poly (indices a η) c := by
  ext1 X
  unfold join pair poly
  rw [sum_indices,Finset.mul_sum,Finset.mul_sum]
  simp only [Side.sign,one_mul,neg_one_mul,fourier_add]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

lemma join_beam (a : Data) (η t : ℝ) (X : Space) :
    Real.sqrt η • join (N a η) (incident a η t) X =
      poly (indices a η) (beam a η (slow a η t)) X := by
  rw [incident_pair,join_pair,Complex.real_smul,poly,poly,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [beam,mul_assoc]

lemma outside {η : ℝ} {j : ℤ} (h : j ∉ indices a η) :
    N a η ≤ 2 * |j - N a η| ∧ N a η ≤ 2 * |j + N a η| := by
  constructor
  · by_contra! hn
    exact h (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨j-N a η,mem_offsets.mpr hn,by omega⟩))
  · by_contra! hn
    exact h (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨j+N a η,mem_offsets.mpr hn,by omega⟩))

def two (n : ℤ) (g : ℤ → ℝ) (j : ℤ) := g (j-n) + g (j+n)

lemma two_sum {g : ℤ → ℝ} (hg : Summable g) (n : ℤ) :
    HasSum (two n g) (2 * ∑' i, g i) := by
  rw [two_mul]
  exact ((Equiv.subRight n).hasSum_iff.mpr hg.hasSum).add
    ((Equiv.addRight n).hasSum_iff.mpr hg.hasSum)

lemma two_nonneg {g : ℤ → ℝ} (hg : ∀ i, 0 ≤ g i) (n j : ℤ) :
    0 ≤ two n g j := add_nonneg (hg _) (hg _)

lemma two_bound {η t r K : ℝ} (hK : 0 < K)
    (h : ∀ j : ℤ, 0 ≤ j → ‖F a η t j‖ ≤ K * weight (m a) (-r) ⟨η,t,j⟩)
    (j : ℤ) : ‖F a η t j‖ ≤ K * two (N a η) (G r) j := by
  have h' (i : ℤ) (hi : 0 ≤ i) : ‖F a η t i‖ ≤ K * G r (i - N a η) := by
    simpa only [G,weight,m, Int.cast_sub] using h i hi
  unfold two
  rcases le_total 0 j with hj|hj
  · exact (h' j hj).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (G_pos _ _).le) hK.le)
  rw [← F_even a η t j]
  have H := h' (-j) (by omega)
  rw [show -j - N a η = -(j + N a η) by omega,G_neg] at H
  exact H.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (G_pos _ _).le) hK.le)

end Band
end DelayedHopf
