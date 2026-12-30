module

public import HopfSolutions.Proof.ScaledCarrier

/-! A left eigenbasis of the four-dimensional relative carrier equation and its exact inverse. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Modal

open Passage Tracks Growth Spectral Carrier Scaled
open scoped DelayedHopf.Field

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}

variable {s u M L : ℝ} {c : ℂ} {I : Set ℝ} {Y₀ : ℝ → Field.Packet}
variable {E D : Field.Packet} {F : Frame} {H₀ : ℝ → Quad}

abbrev Table := Channel → Side → Quad

def row (u v : Quad) : ℂ :=
  u .direct .plus * v .direct .plus + u .direct .minus * v .direct .minus +
    u .reflected .plus * v .reflected .plus + u .reflected .minus * v .reflected .minus

def array (A B C D : ℂ) : Quad
  | .direct,.plus => A
  | .direct,.minus => B
  | .reflected,.plus => C
  | .reflected,.minus => D

def basis (χ : ℝ) : Table
  | .direct,.plus => array 1 1 1 1
  | .direct,.minus => array 1 (-1) 1 (-1)
  | .reflected,.plus => array (conj (beta χ)) 0 (-beta χ) 0
  | .reflected,.minus => array 0 (conj (beta χ)) 0 (-beta χ)

def back (χ : ℝ) : Table
  | .direct,.plus => array (beta χ/4) (beta χ/4) (1/2) 0
  | .direct,.minus => array (beta χ/4) (-beta χ/4) 0 (1/2)
  | .reflected,.plus => array (conj (beta χ)/4) (conj (beta χ)/4) (-1/2) 0
  | .reflected,.minus => array (conj (beta χ)/4) (-conj (beta χ)/4) 0 (-1/2)

def eigen : Quad
  | .direct,.plus => 1
  | .direct,.minus => -1/3
  | .reflected,_ => 0

def act (T : Table) (u : Quad) : Quad := fun i j => row (T i j) u

lemma inverse (χ : ℝ) (u : Quad) : act (back χ) (act (basis χ) u) = u := by
  funext i j
  cases i <;> cases j <;> simp [act,row,basis,array,back,beta] <;> ring

lemma eigenvalue (χ : ℝ) (u : Quad) (i : Channel) (j : Side) :
    act (basis χ) (relativeJ χ u) i j = eigen i j*act (basis χ) u i j := by
  cases i <;> cases j <;> simp [act,row,basis,array,relativeJ,eigen,Channel.coeff,
    Channel.other,Side.other,beta] <;> ring

def Limited (T : Table) (K : ℝ) := ∀ i j l k, ‖T i j l k‖ ≤ K

lemma basis_le (hK : 1 ≤ K) (hc : ‖beta χ‖ ≤ K) : Limited (basis χ) K := by
  intro i j l k
  cases i <;> cases j <;> cases l <;> cases k <;>
    simp [basis,array,hK,hc,zero_le_one.trans hK]

lemma back_le (hK : 1 ≤ K) (hc : ‖beta χ‖ ≤ K) : Limited (back χ) K := by
  intro i j l k
  cases i <;> cases j <;> cases l <;> cases k <;>
    norm_num [back,array,norm_div] <;> linarith

def rayRate (z : ℂ) := max (1/z).re (max (-(1/z).re/3) 0)

lemma eigen_bound (z : ℂ) (i : Channel) (j : Side) : (eigen i j/z).re ≤ rayRate z := by
  cases i <;> cases j
  · exact le_max_left ..
  · have he : (-1/3:ℂ)/z = -(1/z)/3 := by ring
    simp only [eigen,he,Complex.div_ofNat_re,Complex.neg_re]
    exact (le_max_left ..).trans (le_max_right ..)
  all_goals
    simp only [eigen,zero_div,Complex.zero_re]
    exact (le_max_right ..).trans (le_max_right ..)

end Modal
end DelayedHopf
