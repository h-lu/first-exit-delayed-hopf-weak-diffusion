module

public import HopfSolutions.Proof.EdgeTrace

/-! Angular parity, carrier indexing and the two scalings of the transported jet. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Scaled

open Passage Tracks Growth Spectral Carrier

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}

def lane : Channel → Side → ℤ
  | .direct, j => j.sign
  | .reflected, j => -j.sign

lemma lane_other (i : Channel) (j : Side) :
    lane i j.other = -lane i j := by cases i <;> cases j <;> rfl

lemma lane_flip (i : Channel) (j : Side) :
    lane i.other j = -lane i j := by cases i <;> cases j <;> rfl

lemma lane_abs (i : Channel) (j : Side) : |lane i j| = 1 := by
  cases i <;> cases j <;> decide

lemma sign_lane (i : Channel) (j : Side) : signAt i (lane i j) = j := by
  cases i <;> cases j <;> rfl

lemma lane_cases (h : |n| = 1) (i : Channel) :
    n = lane i .plus ∨ n = lane i .minus := by
  rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at h
  cases i <;> simp only [lane,Side.sign,neg_neg] <;> omega

lemma lane_odd (i : Channel) (j : Side) : Odd (lane i j) := by
  cases i <;> cases j <;> rw [Int.odd_iff] <;> decide

def accepts (q : Bool) (n : ℤ) : Prop := if q then Odd n else Even n
def high (q : Bool) (n : ℤ) := accepts q n ∧ 2 ≤ |n|
def scale (η : ℝ) (q : Bool) : ℂ := if q then (Real.sqrt η:ℂ) else (η:ℂ)^2
def part (q : Bool) (η : ℝ) (J : Jet) : Jet := fun i n d =>
  if accepts q n then J i n d / scale η q else 0
def tail (q : Bool) (η : ℝ) (J : Jet) : Jet := fun i n d =>
  if high q n then J i n d / scale η q else 0

def carriers (η : ℝ) (J : Jet) : Field.Packet := fun i j d =>
  J i (lane i j) d / (Real.sqrt η:ℂ)
def bottom (η : ℝ) (J : Jet) (i : Channel) : Field.Series := fun d =>
  J i 0 d / (η:ℂ)^2
def forced (a : Data) (X : Space) (i : Channel) : Field.Series := fun d =>
  -i.coeff (sourceTaylor a X d/a.Λ)

lemma accepts_neg (q : Bool) (n : ℤ) : accepts q (-n) ↔ accepts q n := by
  cases q <;> simp [accepts]

lemma high_neg (q : Bool) (n : ℤ) : high q (-n) ↔ high q n := by
  simp [high,accepts_neg]

lemma high_odd (n : ℤ) : high true n ↔ Odd n ∧ |n| ≠ 1 := by
  simp only [high,accepts,ite_true,Int.odd_iff]
  rcases le_total 0 n with hn|hn
  · rw [abs_of_nonneg hn]; omega
  rw [abs_of_nonpos hn]; omega

lemma high_even (n : ℤ) : high false n ↔ Even n ∧ n ≠ 0 := by
  simp only [high,accepts,Bool.false_eq_true,ite_false,Int.even_iff]
  rcases le_total 0 n with hn|hn
  · rw [abs_of_nonneg hn]; omega
  rw [abs_of_nonpos hn]; omega

lemma tail_even (η : ℝ) (J : Jet) : tail false η J = highEven η J := by
  funext i n d; simp [tail,high_even,highEven,scale]

lemma forced_eq (a : Data) (η : ℝ) (X : Space) (m : ℕ) (r : ℝ) (J : Jet) (i : Channel) :
    forcedError a η X m r J i = pnorm m r (bottom η J i - forced a X i) := by
  simp only [forcedError,pnorm,bottom,forced,Pi.sub_apply,sub_neg_eq_add]

lemma part_lines (h : Lines J) (η : ℝ) (q : Bool) : Lines (part q η J) := by
  intro i d
  exact ((h i d).div_const (scale η q)).indicator {n | accepts q n}

lemma tail_lines (h : Lines J) (η : ℝ) (q : Bool) : Lines (tail q η J) := by
  intro i d
  exact ((h i d).div_const (scale η q)).indicator {n | high q n}

lemma tail_short (h : Short m J) (η : ℝ) (q : Bool) : Short m (tail q η J) := by
  intro i n d hd; simp [tail,h i n d hd]

end Scaled
end DelayedHopf
