module

public import HopfSolutions.Proof.SpinPhase

/-! The exact two-channel decomposition in the rotating frame. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spin

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

lemma angular (a : Data) (χ w) (i : Channel) :
    shiftPhase χ w i + i.coeff a.Λ - i.coeff (beta χ)*w = ((a.p-w:ℝ):ℂ) := by
  cases i <;> simp [Channel.coeff,shiftPhase,Data.Λ,beta] <;> ring

lemma rotated (a : Data) (η χ : ℝ) (P Q J : Jet) (n d) (i : Channel)
    (he : i.coeff (conj ξ) * (i.coeff ζ)^2 = (‖ζ‖:ℂ)^2 * i.other.coeff (conj ξ)) :
    let R := spin ξ P
    let w := ‖ζ‖^2
    shiftPhase χ w i*i.coeff (conj ξ)*P i n d + i.coeff (conj ξ)*
      (-Fast.symbol a η i n*P i n d +
        (Q i n d + (-i.coeff (beta χ)*Tracks.tangent (single ζ) P i n d + J i n d))) =
      leading a χ i n (R i n d) (R i.other n d) + offset a η χ w R i n d +
      spin ξ Q i n d + spin ξ J i n d := by
  dsimp only
  rw [tangent_single]
  simp only [leading,offset,mismatch,detune,spin_apply]
  rw [← angular a χ (‖ζ‖^2) i,Complex.ofReal_pow]
  linear_combination -i.coeff (beta χ)*P i.other n d * he

def Moving (a : Data) (η χ w : ℝ) (ξ : ℂ) (S : Finset ℤ) (m : ℕ)
    (I : Set ℝ) (t : ℝ) (Y : ℝ → Jet) (Q J : Jet) :=
  ∀ i n, n ∈ S → ∀ d, d ≤ m →
    HasDerivWithinAt (fun s => Y s i n d)
      (leading a χ i n (Y t i n d) (Y t i.other n d) +
        offset a η χ w (Y t) i n d + spin ξ Q i n d + spin ξ J i n d) I t

lemma driven (ha : a.Valid) (hP : 0 < B) (η χ ζ)
    (hd : ∀ i n, n ∈ S → ∀ d, d ≤ m →
      HasDerivWithinAt (fun s => Y s i n d)
        (-Fast.symbol a η i n*Y t i n d + (Q i n d + (-i.coeff (beta χ)*
          Tracks.tangent (single (Logistic.model a.p B χ ζ t)) (Y t) i n d + J i n d))) I t) :
    Moving a η χ (‖Logistic.model a.p B χ ζ t‖^2) (Logistic.turn a.p B χ ζ t)
      S m I t (fun s => spin (Logistic.turn a.p B χ ζ s) (Y s)) Q J := by
  intro i n hn d hd'
  have h := (phase_deriv ha.p_pos hP χ ζ t i).hasDerivWithinAt.mul (hd i n hn d hd')
  rw [rotated a η χ (Y t) Q J n d i (model_reflected ..)] at h
  exact h


lemma rows_forced (ha : a.Valid) (hd : Moving a η χ w ξ S m I t Y Q J) :
    Forced S m I t (fun s => rows a χ (Y s)) (eigen a)
      (rows a χ (offset a η χ w (Y t)) + transform a χ ξ Q + transform a χ ξ J) := by
  intro i n hn d hd'
  have h := ((hd i n hn d hd').const_mul (diag χ i n)).add
    ((hd i.other n hn d hd').const_mul (swap a χ i n))
  rw [show i.other.other = i by cases i <;> rfl] at h
  refine h.congr_deriv ?_
  simp only [Pi.add_apply,rows,Pi.smul_apply,smul_eq_mul,transform]
  linear_combination diagonal ha χ i n (Y t i n d) (Y t i.other n d)

end Spin
end DelayedHopf
