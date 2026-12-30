module

public import HopfSolutions.Proof.ScaledReturn

/-! Linearization at the central diagonal, with the frozen four-component operator. -/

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

open Taylor

def contact (P Q : Field.Packet) (i : Channel) (j : Side) :=
  Rebuild.times (P i j) (Q i.other j) + Rebuild.times (Q i j) (P i.other j)

lemma tangent_at (P Q : Field.Packet) (i : Channel) (j : Side) :
    tangent (duo 1 P) (duo 1 Q) i (lane i j) =
      Rebuild.times (Q i j) (Field.pairP P i j + (2:ℂ) • Field.pairP P i j.other) +
      Rebuild.times (P i j) (contact P Q i j + (2:ℂ) • contact P Q i j.other) := by
  apply series_inj
  simp only [tangent,duo_triple,Pi.add_apply,tone_triple]
  cases i <;> cases j <;> norm_num [lane,Side.sign,Channel.other,Side.other,
    contact,Field.pairP,series_times,series_scale,series_plus,map_ofNat] <;> ring

def constant (v : Quad) : Field.Packet := fun i j => flat (v i j)

lemma left_const (z : ℂ) (f : Field.Series) : Rebuild.times (flat z) f = z • f :=
  series_inj (by rw [series_times,series_const,series_scale])

lemma right_const (f : Field.Series) (z : ℂ) : Rebuild.times f (flat z) = z • f :=
  by rw [times_comm,left_const]

lemma mix_const (v : Quad) (i : Channel) (j : Side) :
    Field.pairP (constant v) i j + (2:ℂ) • Field.pairP (constant v) i j.other =
      flat (Field.pair v i j + 2*Field.pair v i j.other) := by
  apply series_inj
  simp only [series_plus,Field.pairP,series_times,constant,series_const,series_scale,
    Field.pair,map_add,map_mul]

def value (P : Field.Packet) (d : ℕ) : Quad := fun i j => P i j d

def differential (v h : Quad) (i : Channel) (j : Side) :=
  h i j*(Field.pair v i j + 2*Field.pair v i j.other) +
    v i j*((v i j*h i.other j + h i j*v i.other j) +
      2*(v i j.other*h i.other j.other + h i j.other*v i.other j.other))

lemma at_constant (v : Quad) (Q : Field.Packet) (i : Channel) (j : Side) (d : ℕ) :
    tangent (duo 1 (constant v)) (duo 1 Q) i (lane i j) d =
      differential v (value Q d) i j := by
  rw [tangent_at,mix_const,right_const]
  simp only [constant,contact,left_const,right_const,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,value,differential]
  ring

lemma normalized (hh : Field.Diag v z) (χ : ℝ) (u : Quad) (i : Channel) (j : Side) :
    -i.coeff (beta χ)*differential v (v*u) i j =
      v i j*(i.coeff (beta χ)/2*u i j + relativeJ χ u i j)/z := by
  have ht (l) : v i l*(v*u) i.other l + (v*u) i l*v i.other l =
      Field.pair v i l*(u i l + u i.other l) := by simp only [Field.pair,Pi.mul_apply]; ring
  rw [differential,ht,ht,hh,hh,relativeJ,Pi.mul_apply,Pi.mul_apply]
  ring

lemma nonzero (hh : Field.Diag v z) (hz : z ≠ 0) (i j) : v i j ≠ 0 := by
  have he := hh i j
  rw [Field.pair] at he
  exact left_ne_zero_of_mul (he.symm ▸ div_ne_zero (by simp) (mul_ne_zero (by norm_num) hz))

end Scaled
end DelayedHopf
