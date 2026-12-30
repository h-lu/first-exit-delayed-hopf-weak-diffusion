module

public import HopfSolutions.Proof.BandState

/-! Smoothness of the finite system and preservation of the real symmetry. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c h k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

def force (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (t : ℝ) :=
  fastRhs a η χ X (fromVertex a b η χ X t)

def field (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (S : Finset ℤ) (m : ℕ)
    (z : ℝ × State S m) : State S m :=
  sample S m (force a b η χ X z.1 (lift z.2))

lemma reflected (a b η χ X t) (q : State S m) (n d) :
    force a b η χ X t (lift q) .reflected n d =
      conj (force a b η χ X t (lift q) .direct (-n) d) := by
  have h := Modulated.rhs_rev a η χ X ((0:ℝ):ℂ) (fromVertex a b η χ X t) (lift q)
  rw [rev_lift,Complex.conj_ofReal,Complex.conj_ofReal,Modulated.rhs_real] at h
  simp only [AddCircle.coe_zero,add_zero] at h
  exact congrFun (congrFun (congrFun h .reflected) n) d

lemma read_smooth (S : Finset ℤ) (m n d) :
    ContDiff ℝ 1 (fun z : ℝ × State S m => read z.2 n d) := by
  by_cases hn : n ∈ S
  · by_cases hd : d ≤ m
    · simp only [read_in _ hn hd]
      exact (contDiff_apply ..).comp ((contDiff_apply ..).comp contDiff_snd)
    simp only [read,hn,hd,dite_false,dite_true]
    exact contDiff_const
  simp only [read,hn,dite_false]
  exact contDiff_const

lemma lift_smooth (S : Finset ℤ) (m i n d) :
    ContDiff ℝ 1 (fun z : ℝ × State S m => lift z.2 i n d) := by
  cases i with
  | direct => exact read_smooth S m n d
  | reflected => exact Complex.conjCLE.contDiff.comp (read_smooth S m (-n) d)

lemma cubic_smooth (hs : Symmetric S) (m i n d) :
    ContDiff ℝ 1 (fun z : ℝ × State S m => cubic (lift z.2) i n d) := by
  simp only [finite_cubic (lift_kept hs _)]
  exact ContDiff.sum fun _ _ => ContDiff.sum fun _ _ => ContDiff.sum fun _ _ =>
    (ContDiff.sum fun _ _ => (lift_smooth ..).mul (lift_smooth ..)).mul (lift_smooth ..)

lemma smooth (hs : Symmetric S) (a b η χ X m) : ContDiff ℝ 1 (field a b η χ X S m) := by
  refine contDiff_pi.mpr fun n => contDiff_pi.mpr fun d => ?_
  have ht : ContDiff ℝ 1 (fun z : ℝ × State S m => (fromVertex a b η χ X z.1:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_fst))
  simp only [field,sample,force,fastRhs]
  exact (((((ht.sub contDiff_const).sub contDiff_const).mul (lift_smooth ..)).add
    (contDiff_const.mul ((contDiff_const.mul (lift_smooth ..)).add
    (contDiff_const.mul (lift_smooth ..))))).sub
    (contDiff_const.mul (cubic_smooth hs ..))).add contDiff_const

end Band
end DelayedHopf
