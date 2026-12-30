module

public import HopfSolutions.Proof.BandRun

/-! The Cauchy problem closes as soon as its polynomial norms are controlled on every prefix. -/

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

def price (m : ℕ) (r A : ℝ) := ∑ d ∈ Finset.range (m+1), A / r^d

lemma state_bound (hr : 0 < r) (hA : 0 ≤ A) {q : State S m}
    (hh : ∀ n ∈ S, pnorm m r (lift q .direct n) ≤ A) : ‖q‖ ≤ price m r A := by
  have h : 0 ≤ price m r A := by unfold price; positivity
  rw [pi_norm_le_iff_of_nonneg h]
  intro n
  rw [pi_norm_le_iff_of_nonneg h]
  intro d
  have hd := Nat.le_of_lt_succ d.isLt
  have hx := (pnorm_point hr.le hd _).trans (hh _ n.property)
  rw [lift,read_in _ n.property hd,← le_div_iff₀ (pow_pos hr _)] at hx
  exact hx.trans (Finset.single_le_sum (f := fun d : ℕ => A / r^d)
    (fun _ _ => by positivity) (Finset.mem_range.mpr d.isLt))

theorem exists_run (hs : Symmetric S) (ht : 0 ≤ T) (hp : rev P = P)
    (hr : 0 < r) (hA : 0 ≤ A)
    (hb : ∀ t ∈ Icc 0 T, ∀ U, Run a b η χ X S m P t U →
      ∀ n ∈ S, pnorm m r (U t .direct n) ≤ A) :
    ∃ U, Run a b η χ X S m P T U := by
  have h : ‖sample S m P‖ ≤ max ‖sample S m P‖ (price m r A) := le_max_left ..
  have hu (t) (ht : t ∈ Icc 0 T) (q) (hq : Orbit (field a b η χ X S m) (sample S m P) t q) :
      ‖q t‖ ≤ max ‖sample S m P‖ (price m r A) :=
    le_max_of_le_right (state_bound hr hA (hb _ ht _ (of_orbit hs ht.1 hp hq)))
  obtain ⟨q,hq⟩ := IVP (smooth hs a b η χ X m) ht h hu
  exact ⟨_,of_orbit hs ht hp hq⟩

end Band
end DelayedHopf
