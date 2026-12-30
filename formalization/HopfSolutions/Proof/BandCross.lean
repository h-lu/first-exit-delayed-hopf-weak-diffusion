module

public import HopfSolutions.Proof.BandCubic
public import HopfSolutions.Proof.ScaledTriple

/-! The cubic after removing both the mixed solution and the scalar solution. -/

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

open Fast

lemma cross (hr : 0 < r) (hq : Budget m r B Q) (hj : Budget m r D J) :
    Control m r freq (cubic (Q+J) - cubic Q - cubic J) (3*B^2*D + 3*D^2*B) := by
  have hs : Scaled.Mass m r Q B := ⟨hq.lines hr,hq.bound⟩
  have ht : Scaled.Mass m r J D := ⟨hj.lines hr,hj.bound⟩
  rw [Scaled.cubic_sum hs.lines ht.lines,show cubic Q + Tracks.tangent Q J +
    Tracks.tangent J Q + cubic J - cubic Q - cubic J =
    Tracks.tangent Q J + Tracks.tangent J Q by abel]
  exact ((hs.tangent ht hr).add (ht.tangent hs hr) hr.le).bound

lemma two_backgrounds (hr : 0 < r) (hq : Budget m r B Q) (hj : Budget m r D J)
    (he : Budget m r A (P-Q-J)) :
    Control m r freq (cubic P - cubic Q - cubic J)
      (3*(A+(B+D))^2*A + (3*B^2*D + 3*D^2*B)) := by
  rw [sub_sub] at he
  have hg := hq.add hr.le hj
  have hp := he.add hr.le hg
  rw [sub_add_cancel] at hp
  have hh := cubic_diff hr hp (hg.le (le_add_of_nonneg_left he.nn)) he
  rw [show cubic P - cubic Q - cubic J =
    (cubic P - cubic (Q+J)) + (cubic (Q+J)-cubic Q-cubic J) by abel]
  exact add_control hr.le freq_one hh (cross hr hq hj)

lemma excess_off (hr : 0 < r) (hp : Kept S m P) (hb : Budget m r A P)
    (hj : Budget m r A J) (hl : low J = J) (he : Budget m r D (P-J)) :
    Control m r freq (excess P (low P) J) (6*A*D*high S m r P) := by
  apply excess_bound hr hb (budget_low hr.le hb) hj (budget_high hr.le hp) he
  have h : low (P-J) = low P - J := by
    conv_rhs => rw [← hl]
    funext i n
    by_cases hn : n = 0 <;> simp [low,hn]
  rw [← h]
  exact budget_low hr.le he

end Band
end DelayedHopf
