module

public import HopfSolutions.Proof.ShiftMass

/-! Algebra of spatial differentiation and the small-degree projection. -/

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

open Modulated

lemma cubic_cut (hd : d ≤ m) (P : Jet) (i n) :
    cubic (truncate m P) i n d = cubic P i n d := by
  unfold cubic
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hj hk
  simp only [truncate,ite_eq_left (show j ≤ m by omega),ite_eq_left (show k ≤ m by omega),
    ite_eq_left (show d-j-k ≤ m by omega)]

lemma dz_cut (U : ℂ → Jet) (m : ℕ) (ξ : ℂ) :
    dz (fun w => truncate m (U w)) ξ = truncate m (dz U ξ) := by
  funext i n d
  by_cases hd : d ≤ m <;> simp [dz,truncate,hd]

lemma dy_sub (P Q : Jet) : dy (P-Q) = dy P - dy Q := by
  funext i n d
  simp [dy,gradient,mul_sub]

lemma second_cut (m : ℕ) (P : Jet) :
    truncate m (dy (dy P)) - dy (dy (truncate m P)) = edge m (dy P) + dy (edge m P) := by
  rw [← truncate_dy,← truncate_dy,dy_sub]
  abel

def lost (a : Data) (η : ℝ) (m : ℕ) (P : Jet) : Jet :=
  (fun i n => Growth.dx a η i n • (edge m P i n)) +
  (fun i n => diffusion a η i • ((edge m (dy P) + dy (edge m P)) i n))

lemma rhs_cut (hd : d ≤ m) (a : Data) (η χ : ℝ) (X : Space) (ξ z : ℂ) (P : Jet) (i n) :
    rhs a η χ X ξ z P i n d - rhs a η χ X ξ z (truncate m P) i n d =
      η * lost a η m P i n d := by
  have h : truncate m P i n d = P i n d := ite_eq_left hd
  have h₁ : truncate m (dy P) i n d = dy P i n d := ite_eq_left hd
  have h₂ : truncate m (dy (dy P)) i n d = dy (dy P) i n d := ite_eq_left hd
  simp only [lost,← second_cut]
  simp only [← truncate_dy,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
    smul_eq_mul,h₁,h₂,rhs,h,cubic_cut hd]
  simp only [dy,gradient,Growth.dx,diffusion,eps,Complex.ofReal_pow,Nat.cast_add,Nat.cast_one]
  ring

lemma edge_short (P : Jet) (m : ℕ) : Short m (edge m P) := by
  intro i n d hd
  simp [edge,ne_of_gt hd]

lemma lost_short (a : Data) (η : ℝ) (m : ℕ) (P : Jet) : Short m (lost a η m P) := by
  intro i n d hd
  simp only [lost,Pi.add_apply,Pi.smul_apply,edge_short P m i n d hd,
    edge_short (dy P) m i n d hd,dy_short (edge_short P m) i n d hd,smul_zero,add_zero]

def diff (a : Data) (η χ : ℝ) (X : Space) (ξ c z : ℂ) (m : ℕ) (U : ℂ → Jet) :=
  dz U ξ - dy (U ξ) - (c/η) • truncate m (rhs a η χ X ξ z (U ξ))

lemma diff_cut (he : 0 < η) (a : Data) (χ : ℝ) (X : Space) (ξ c z : ℂ) (m : ℕ)
    (U : ℂ → Jet) :
    diff a η χ X ξ c z m (fun w => truncate m (U w)) =
      truncate m (diff a η χ X ξ c z m U) + edge m (U ξ) + c • lost a η m (U ξ) := by
  unfold diff
  rw [dz_cut,← truncate_dy]
  funext i n d
  by_cases hd : d ≤ m
  · simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,truncate,ite_eq_left hd]
    have h := rhs_cut hd a η χ X ξ z (U ξ) i n
    have hn := Complex.ofReal_ne_zero.mpr he.ne'
    rw [sub_eq_iff_eq_add.mp h]
    field_simp
    ring
  have h₁ := lost_short a η m (U ξ) i n d (not_le.mp hd)
  have h₂ := dy_short (short_trunc m (U ξ)) i n d (not_le.mp hd)
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,h₁,h₂,smul_zero]
  simp [truncate,hd]

end Shift
end DelayedHopf
