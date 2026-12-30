module

public import HopfSolutions.Proof.BandField
public import HopfSolutions.Proof.FastEquation

/-! A finite Cauchy evolution represented on the original integer modes. -/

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

structure Run (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (S : Finset ℤ) (m : ℕ)
    (P : Jet) (T : ℝ) (U : ℝ → Jet) : Prop where
  symmetry : Symmetric S
  positive : 0 ≤ T
  kept : ∀ t, Kept S m (U t)
  real : ∀ t, rev (U t) = U t
  init : ∀ i n, n ∈ S → ∀ d, d ≤ m → U 0 i n d = P i n d
  deriv : ∀ t ∈ Icc 0 T, ∀ i n, n ∈ S → ∀ d, d ≤ m →
    HasDerivAt (fun s => U s i n d) (force a b η χ X t (U t) i n d) t

lemma of_orbit (hs : Symmetric S) (ht : 0 ≤ T) (hp : rev P = P)
    {q : ℝ → State S m} (h : Orbit (field a b η χ X S m) (sample S m P) T q) :
    Run a b η χ X S m P T (fun t => lift (q t)) := by
  have hd (t) (ht : t ∈ Icc 0 T) (n) (hn : n ∈ S) (d) (hd : d ≤ m) :
      HasDerivAt (fun s => read (q s) n d) (force a b η χ X t (lift (q t)) .direct n d) t := by
    simp only [read_in _ hn hd]
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (h.2 t ht) ⟨n,hn⟩) ⟨d,by omega⟩
  refine ⟨hs,ht,fun t => lift_kept hs _,fun t => rev_lift _,?_,?_⟩
  · intro i n hn d hd
    rw [h.1]
    exact initial hs hp hn hd i
  intro t h₁ i n hn d h₂
  cases i with
  | direct => exact hd t h₁ n hn d h₂
  | reflected =>
    rw [reflected]
    exact (hd t h₁ _ ((hs n).mpr hn) d h₂).star

namespace Run
variable (g₀ : Run a b η χ X S m P T U)
include g₀

lemma restrict (ht : t ∈ Icc 0 T) : Run a b η χ X S m P t U :=
  ⟨g₀.symmetry,ht.1,g₀.kept,g₀.real,g₀.init,
    fun s hs => g₀.deriv s ⟨hs.1,hs.2.trans ht.2⟩⟩

lemma cont (i n d) : ContinuousOn (fun s => U s i n d) (Icc 0 T) := by
  by_cases hn : n ∈ S
  · by_cases hd : d ≤ m
    · exact fun t ht => (g₀.deriv _ ht _ _ hn _ hd).continuousAt.continuousWithinAt
    exact continuousOn_const.congr fun t _ => (g₀.kept t).1 i n d (not_le.mp hd)
  exact continuousOn_const.congr fun t _ => congrFun ((g₀.kept t).2 i n hn) d

lemma fast (ht : t ∈ Icc 0 T) (i) (hn : n ∈ S) (hd : d ≤ m) :
    let F := Fast.actual a b η χ X
    HasDerivWithinAt (fun s => U s i n d)
      (-F.heat i n*U t i n d + F.load t (U t) i n d) (Icc 0 T) t := by
  dsimp only
  rw [Fast.actual_rhs]
  exact (g₀.deriv _ ht _ _ hn _ hd).hasDerivWithinAt

end Run

end Band
end DelayedHopf
