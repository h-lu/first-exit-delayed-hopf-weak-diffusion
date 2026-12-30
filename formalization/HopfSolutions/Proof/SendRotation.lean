module

public import HopfSolutions.Proof.SendUnits

/-! The unit spatial modulation, fixed field multipliers and alternating spectra. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample} {ζ : ι → ℂ} {q : Bool}

def root (a : Data) := a.Λ ^ (1/2:ℂ)
def factor (a : Data) (r : ℂ) (q : Bool) (i : Channel) :=
  normalizer a r i * (if q then root a else 1)
def rotate (a : Data) (r t : ℂ) (q : Bool) (i : Channel) (n : ℤ) := factor a r q i * t^n
def unit (a : Data) (q : Bool) (i : Channel) := ‖factor a 1 q i‖

lemma root_sq (a : Data) : root a^2 = a.Λ := half_sq ..

lemma root_ne (a : Data) : root a ≠ 0 := by
  apply mt (congrArg (fun z : ℂ => z^2))
  simpa only [root_sq,zero_pow (by decide : 2 ≠ 0)] using (Data.Valid.Λ_ne (a := a))

lemma normal_ne {r : ℂ} (hr : r ≠ (0:ℂ)) (a : Data) (i : Channel) : normalizer a r i ≠ 0 := by
  cases i <;> simp [normalizer,Complex.I_ne_zero,hr]

lemma factor_ne {r : ℂ} (hr : r ≠ 0) (a : Data) (q : Bool) (i : Channel) :
    factor a r q i ≠ 0 := by cases q <;> simp [factor,normal_ne hr,root_ne]

lemma unit_pos (a : Data) (q : Bool) (i : Channel) : 0 < unit a q i :=
  norm_pos_iff.mpr (factor_ne one_ne_zero a q i)

lemma unit_ne {r : ℂ} (hr : ‖r‖ = 1) : r ≠ 0 :=
  norm_ne_zero_iff.mp (hr.trans_ne one_ne_zero)

lemma rotate_abs {r : ℂ} (hr : ‖r‖ = 1) (ht : ‖t‖ = 1) (a : Data)
    (q : Bool) (i : Channel) (n : ℤ) : ‖rotate a r t q i n‖ = unit a q i := by
  simp only [rotate,norm_mul,norm_zpow,ht,one_zpow,mul_one,unit,factor]
  cases i <;> simp [normalizer,hr]

lemma normal_mul {r : ℂ} (hr : r ≠ 0) (a : Data) (i : Channel) :
    normalizer a r i * normalizer a r i.other = -1 := by
  have h : normalizer a r .direct * normalizer a r .reflected = -1 := by
    rw [normalizer,normalizer,neg_mul,neg_div,Real.exp_neg,Complex.ofReal_inv]
    have he : (Real.exp (a.p*π/2):ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    field_simp
    exact Complex.I_sq
  cases i
  · exact h
  · rw [mul_comm]; exact h

def piece (a : Data) (o : Sample) (z : ℂ) (q : Bool) (i : Channel) (n : ℤ) :=
  if accepts q n then o.enlarge a z i n else 0

def physical (a : Data) (o : Sample) (z : ℂ) (q : Bool) (i : Channel) (n : ℤ) :=
  raw o.η q (o.U (o.time a z)) i n 0

lemma piece_eq (a : Data) (o : Sample) (z : ℂ) (q : Bool) (i : Channel) (n : ℤ) :
    piece a o z q i n = physical a o z q i n / rotate a o.r o.t q i n := by
  unfold piece physical raw
  split
  · rename_i hn
    rw [Sample.enlarge]
    cases q
    · rw [ite_eq_right (Int.not_odd_iff_even.mpr hn)]
      simp only [weight,rotate,factor,Bool.false_eq_true,ite_false,mul_one,div_eq_mul_inv,
        mul_inv_rev]
      ring
    · rw [ite_eq_left (show Odd n from hn)]
      simp only [weight,rotate,factor,root,ite_true,div_one,mul_right_comm]
  · exact (zero_div _).symm

lemma full_eq (a : Data) (o : Sample) (z : ℂ) (i : Channel) (n : ℤ) :
    o.enlarge a z i n = piece a o z (kind n) i n := (ite_eq_left (accepts_kind n)).symm

end Emission
end DelayedHopf
