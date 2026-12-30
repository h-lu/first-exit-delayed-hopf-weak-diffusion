module

public import HopfSolutions.Proof.FieldShift

/-! Normalized cubic and quintic, and their exact finite increments. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Field

open Branch Taylor Carrier

variable {a : Data} {η χ χ₀ r R K B C H θ δ ε R₀ : ℝ} {t z w e : ℂ}
variable {i : Channel} {j : Side} {Y X : Space} {A : Waves} {W : Space → Factors}
variable {u v h b D : Quad} {y : ℝ} {f g : ℝ → ℂ} {n m : ℕ}

def tri (χ : ℝ) (u v w : Quad) : Quad := fun i j =>
  i.coeff (beta χ)/6 * u i j * (v i j*w i.other j + 2*(v i j.other*w i.other j.other))

def quint (a : Data) (χ : ℝ) (u : Quad) : Quad := fun i j => G a χ u i j / 36

def slope (χ : ℝ) (u v : Quad) (e : ℂ) : Quad :=
  let w := u + e • v
  tri χ v w w + tri χ u v w + tri χ u u v

def Jerror (a : Data) (χ : ℝ) (u v : Quad) (e : ℂ) : Quad := fun i j =>
  gammaShift a χ * tri χ u u u i j + (1+i.coeff (beta χ)/2)*v i j -
    slope χ u v e i j - quint a χ (u + e • v) i j

def defect (a : Data) (χ : ℝ) (u v : Quad) (e z : ℂ) : Quad := fun i j =>
  Jerror a χ u v e i j + z*i.coeff a.lam*(gammaShift a χ * u i j - v i j)

lemma slope_origin (χ : ℝ) (v : Quad) (i j) :
    slope χ 1 v 0 i j = i.coeff (beta χ)/2*v i j + relativeJ χ v i j := by
  simp only [slope,tri,Pi.add_apply,Pi.one_apply,zero_smul,add_zero,relativeJ]
  ring

lemma quint_origin (a : Data) (χ : ℝ) (i j) :
    quint a χ 1 i j = i.coeff (resonant a χ) := by
  cases i <;> simp [quint,G,pair,Channel.coeff,Channel.other,resonant,map_ofNat]

lemma defect_origin (hv : Corrector a χ v) (i j) :
    defect a χ 1 v 0 0 i j = 0 := by
  have he := hv.2 i j
  have h : i.coeff (resonant a χ - gammaShift a χ / 2 * beta χ) =
      i.coeff (resonant a χ) - gammaShift a χ / 2 * i.coeff (beta χ) := by
    cases i <;> simp [Channel.coeff,map_ofNat]
  rw [h] at he
  rw [defect,Jerror,slope_origin,zero_smul,add_zero,quint_origin]
  simp only [tri,Pi.one_apply]
  linear_combination he

lemma change_cubic (χ : ℝ) (u v : Quad) (e : ℂ) (i j) :
    let w := u + e • v
    tri χ w w w i j = tri χ u u u i j + e*slope χ u v e i j := by
  simp only [slope,tri,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def Diag (h : Quad) (z : ℂ) : Prop := ∀ i j, pair h i j = -1/(6*z)

lemma Diag.pair_eq (hh : Diag h z) (u : Quad) (i j) :
    pair (h*u) i j = -1/(6*z) * pair u i j := by
  rw [← hh i j]
  simp only [pair,Pi.mul_apply]
  ring

lemma Diag.cubic (hh : Diag h z) (a : Data) (χ : ℝ) (u : Quad) (i j) :
    F a χ (h*u) i j = h i j * (i.coeff a.lam * u i j + tri χ u u u i j / z) := by
  rw [F,hh.pair_eq,hh.pair_eq,tri]
  simp only [Pi.mul_apply,pair]
  ring

lemma Diag.quintic (hh : Diag h z) (a : Data) (χ : ℝ) (u : Quad) (i j) :
    G a χ (h*u) i j = h i j * quint a χ u i j / z^2 := by
  rw [G,hh.pair_eq,hh.pair_eq,quint,G]
  simp only [Pi.mul_apply]
  ring


lemma Diag.identity (hh : Diag h z) (hz : z ≠ 0) (a : Data) (η χ : ℝ) (u v : Quad) (i j) :
    let e := (η:ℂ)/z
    let b := h*(u+e • v)
    (1+e*gammaShift a χ)*F a χ (h*u) i j +
      η/z^2 * h i j*(1+i.coeff (beta χ)/2)*v i j -
        F a χ b i j - η*G a χ b i j =
      η/z^2 * h i j * defect a χ u v e z i j := by
  dsimp only
  rw [hh.cubic,hh.cubic,hh.quintic,change_cubic χ u v ((η:ℂ)/z) i j,defect,Jerror]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

end Field
end DelayedHopf
