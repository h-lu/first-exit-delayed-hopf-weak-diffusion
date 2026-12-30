module

public import HopfSolutions.Proof.BandMean

/-! A Lipschitz remainder about a third argument, with one explicitly distinguished input. -/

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

def excess (P Q J : Jet) := cubic P - cubic Q - Tracks.tangent J (P-Q)

lemma excess_eq (hp : Lines P) (hq : Lines Q) (hj : Lines J) :
    excess P Q J =
    (Tracks.triple (P-Q) (P-J) P + Tracks.triple (P-Q) J (P-J)) +
    (Tracks.triple (Q-J) (P-Q) P + Tracks.triple J (P-Q) (P-J)) +
    (Tracks.triple (Q-J) Q (P-Q) + Tracks.triple J (Q-J) (P-Q)) := by
  have hu := hp.sub hq
  rw [excess,Tracks.cubic_sub hp hq,Tracks.tangent,
    triple_sub2 hu hj hp hp,triple_sub3 hu hj hj hp,
    triple_sub1 hj hu hp hq,triple_sub3 hj hu hj hp,
    triple_sub1 hj hq hu hq,triple_sub2 hj hj hu hq]
  abel

lemma excess_bound (hr : 0 < r) (hp : Budget m r A P) (hq : Budget m r A Q)
    (hj : Budget m r A J) (hb : Budget m r B (P-Q)) (hd : Budget m r D (P-J))
    (he : Budget m r D (Q-J)) :
    Control m r freq (excess P Q J) (6*A*D*B) := by
  rw [excess_eq (hp.lines hr) (hq.lines hr) (hj.lines hr)]
  have h₁ := add_control hr.le freq_one (triple_est hr hb hd hp) (triple_est hr hb hj hd)
  have h₂ := add_control hr.le freq_one (triple_est hr he hb hp) (triple_est hr hj hb hd)
  have h₃ := add_control hr.le freq_one (triple_est hr he hq hb) (triple_est hr hj he hb)
  exact fun i => (add_control hr.le freq_one (add_control hr.le freq_one h₁ h₂) h₃ i).le
    (le_of_eq (by ring))

lemma quadratic (hr : 0 < r) (hp : Budget m r A P) (hq : Budget m r A Q)
    (hd : Budget m r D (P-Q)) :
    Control m r freq (excess P Q Q) (6*A*D^2) := by
  rw [sq,← mul_assoc]
  exact excess_bound hr hp hq hq hd hd (by rw [sub_self]; exact (budget_zero ..).le hd.nn)

lemma cubic_off (hr : 0 < r) (hp : Kept S m P) (hb : Budget m r A P) :
    high S m r (cubic P) ≤ 2*(3*A^2*high S m r P) := by
  have hc := total_bound
    (cubic_diff hr hb (budget_low hr.le hb) (budget_high hr.le hp)) (S.erase 0)
  apply le_trans _ hc
  exact le_of_eq (total_congr (fun i n hn d _ => by
    simp [low_cubic _ _ (Finset.mem_erase.mp hn).1]) r)

lemma cubic_center (hr : 0 < r) (hp : Kept S m P) (hb : Budget m r A P) (i) :
    ‖cubic P i 0 0 - P i 0 0*P i 0 0*P i.other 0 0‖ ≤ 6*A*high S m r P^2 := by
  have hc := quadratic hr hb (budget_low hr.le hb) (budget_high hr.le hp)
  have hv := hc i {0}
  rw [Finset.sum_singleton,show freq 0 = 1 by simp [freq],one_mul] at hv
  have hh := (pnorm_point hr.le (Nat.zero_le _) _).trans hv
  simpa only [pow_zero,mul_one,line,excess,Pi.sub_apply,tangent_cancel,Pi.zero_apply,
    sub_zero,low_constant] using hh

end Band
end DelayedHopf
