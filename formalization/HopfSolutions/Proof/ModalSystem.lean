module

public import HopfSolutions.Proof.ModalNorm

/-! Central amplitude normalization commutes with the projected spatial operator. -/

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

variable {T : Table} {Z : Field.Series → ℝ} {l₀ : Channel} {k : Side}

def relative (v : Quad) (P : Field.Packet) : Field.Packet := fun i j => (v i j)⁻¹ • P i j

def coords (χ : ℝ) (v : Quad) (P : Field.Packet) := mix (basis χ) (relative v P)

def diffusion (a : Data) (η : ℝ) (m : ℕ) (P : Field.Packet) : Field.Packet :=
  fun i j => spaceTerm a η i (lane i j) (project m (P i j))

def remainder (a : Data) (χ : ℝ) (v : Quad) (P D E : Field.Packet) : Field.Packet :=
  fun i j => i.coeff a.lam • D i j +
    (react χ P D i j - react χ (constant v) D i j) + E i j

lemma expand (hv : ∀ i j, v i j ≠ 0) (P : Field.Packet) (d : ℕ) :
    v * value (relative v P) d = value P d := by
  funext i j
  simp only [value,relative,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ (hv i j),one_mul]

lemma central (hh : Field.Diag v z) (hz : z ≠ 0) (χ : ℝ) (P : Field.Packet)
    (d : ℕ) (i j) :
    react χ (constant v) P i j d =
      v i j*(i.coeff (beta χ)/2*relative v P i j d +
        relativeJ χ (value (relative v P) d) i j)/z := by
  have hu := normalized hh χ (value (relative v P) d) i j
  rw [expand (nonzero hh hz)] at hu
  rw [react,Pi.smul_apply,smul_eq_mul,at_constant]
  exact hu

lemma project_mul (z : ℂ) (f : Field.Series) (m : ℕ) :
    project m (z • f) = z • project m f := by
  funext d
  by_cases hd : d ≤ m <;> simp [project,hd]

lemma diffusion_commute (a : Data) (η : ℝ) (m : ℕ) (P : Field.Packet) (v : Quad) :
    diffusion a η m (relative v P) = relative v (diffusion a η m P) := by
  funext i j
  rw [diffusion,relative,project_mul,spaceTerm,spatial_mul]
  rfl

def relSource (a : Data) (η χ : ℝ) (m : ℕ) (v : Quad) (P D E : Field.Packet) :=
  diffusion a η m (relative v D) + relative v (remainder a χ v P D E)

lemma relative_eq (hv : Field.Diag v z) (hz : z ≠ 0)
    (a : Data) (η χ : ℝ) (m : ℕ) (P D E : Field.Packet) (d : ℕ) (i j) :
    ((i.coeff a.lam * D i j d + (diffusion a η m D i j d +
      (react χ P D i j d + E i j d))) * v i j -
      D i j d * (v i j*(i.coeff (beta χ)/2)/z)) / (v i j)^2 =
      relativeJ χ (value (relative v D) d) i j / z +
        relSource a η χ m v P D E i j d := by
  have hh := nonzero hv hz i j
  rw [relSource,diffusion_commute]
  simp only [remainder,relative,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    central hv hz]
  field_simp
  ring


def CentralD (χ : ℝ) (H₀ : ℝ → Quad) (s : ℝ) (z : ℂ) :=
  ∀ i j, HasDerivAt (fun x => H₀ x i j) (H₀ s i j*(i.coeff (beta χ)/2)/z) s

lemma relative_D (hv : Field.Diag (H₀ s) z) (hz : z ≠ 0)
    (hh : CentralD χ H₀ s z) (hu : Evolution a η χ m P E Y₀ I s) (hd : d ≤ m)
    (i : Channel) (j : Side) :
    HasDerivWithinAt (fun y => relative (H₀ y) (Y₀ y) i j d)
      (relativeJ χ (value (relative (H₀ s) (Y₀ s)) d) i j/z +
        relSource a η χ m (H₀ s) P (Y₀ s) E i j d) I s := by
  rw [← relative_eq hv hz]
  have h := (hu i j d hd).div (hh i j).hasDerivWithinAt (nonzero hv hz i j)
  have he : (fun y => relative (H₀ y) (Y₀ y) i j d) =
      (fun y => Y₀ y i j d) / (fun y => H₀ y i j) := by
    funext y; simp [relative,div_eq_mul_inv,mul_comm]
  rw [he]
  exact h

lemma mix_D (h : ∀ i j, HasDerivWithinAt (fun t => Y₀ t i j d) (v i j) I s)
    (T : Table) (i j) :
    HasDerivWithinAt (fun t => mix T (Y₀ t) i j d) (act T v i j) I s := by
  let g (l k) := (h l k).const_mul (T i j l k)
  exact (((g .direct .plus).add (g .direct .minus)).add
    (g .reflected .plus)).add (g .reflected .minus)

lemma shift_eq (u v : Quad) (z : ℂ) (T : Table) (i j) :
    act T (fun l k => u l k / z + v l k) i j = act T u i j / z + act T v i j := by
  simp only [act,row]; ring

lemma coords_D (hv : Field.Diag (H₀ s) z) (hz : z ≠ 0)
    (hh : CentralD χ H₀ s z) (hu : Evolution a η χ m P E Y₀ I s) (i j)
    (d : ℕ) (hd : d ≤ m) :
    HasDerivWithinAt (fun y => coords χ (H₀ y) (Y₀ y) i j d)
      (eigen i j/z*coords χ (H₀ s) (Y₀ s) i j d +
        mix (basis χ) (relSource a η χ m (H₀ s) P (Y₀ s) E) i j d) I s := by
  have he := mix_D (Y₀ := fun y => relative (H₀ y) (Y₀ y)) (d := d)
    (v := fun i j => relativeJ χ (value (relative (H₀ s) (Y₀ s)) d) i j/z +
      value (relSource a η χ m (H₀ s) P (Y₀ s) E) d i j)
    (relative_D hv hz hh hu hd) (basis χ) i j
  rw [shift_eq,eigenvalue,mul_div_right_comm] at he
  exact he
end Modal
end DelayedHopf
