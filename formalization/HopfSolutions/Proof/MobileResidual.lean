module

public import HopfSolutions.Proof.MobileUpper

/-! The full corrector identity along the translated initial and singular sections. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Mobile

open Branch Taylor Carrier DelayedHopf.Field
variable {a : Data} {η χ χ₀ r R K B C H θ δ ε R₀ : ℝ} {t z w e : ℂ}
variable {i : Channel} {j : Side} {Y X : Space} {A : Waves} {W : Space → Factors}
variable {u v h b D : Quad} {y : ℝ} {f g : ℝ → ℂ} {n m : ℕ}
variable {L N : ℝ} {U : ℝ → Quad}

def ratio (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) (y : ℝ) : Quad :=
  fun i j => Complex.exp (advance a η χ X t i j y)

def change (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) (y : ℝ) :=
  (η:ℂ)/offset a η χ X t y


variable (q : Upper a η χ χ₀ K R B C H δ θ r A W X z t)
include q

lemma disk_change : Disk R (2*η/r) (change a η χ X t) := by
  have hh := (q.sector.disk_inv q.fit').scale (η:ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg q.ep.le] at hh
  apply (hh.mono le_rfl (show η*(2/r) ≤ 2*η/r from le_of_eq (by ring))).congr
  intro y _
  exact (div_eq_mul_inv ..).symm

lemma disk_defect (hc : Control a χ₀ N) (i : Channel) (j : Side) :
    Disk R (N*bound a χ₀ K B C H η r)
      (fun y => defect a χ (ratio a η χ X t y) (correctorVector a χ)
        (change a η χ X t y) (offset a η χ X t y) i j) := by
  obtain ⟨hL,h₁,h₂,h₃⟩ := bounds q.toTip
  exact hc.disk q.phase hL
    (fun i j => (exp_error (q.advanced i j) q.budget).mono le_rfl h₁)
    ((disk_change q).mono le_rfl h₂) ((q.sector.disk_norm q.fit').mono le_rfl h₃) i j

lemma error_identity (hy : |y| ≤ R) (v : Quad) (i : Channel) (j : Side) :
    let d := offset a η χ X t y
    error a η χ W v (X+(y:Space)) (t+clock a η X y) i j =
      η/d^2 * diag a η χ X t i j y *
        defect a χ (ratio a η χ X t y) v (change a η χ X t y) d i j := by
  let d := offset a η χ X t y
  let Y := X+(y:Space)
  let h := diagonal a η χ Y d
  have hn : d ≠ 0 := Complex.slitPlane_ne_zero (q.sector.safe (q.fit'.real_le hy)).1
  have ht : Diag h d :=
    fun i j => diag_pair a η χ Y j (q.inputs.nonzero (hy.trans le_rfl) j) hn i
  have hu : extended a W Y (shiftedArg a η χ Y (t+clock a η X y)) = h * ratio a η χ X t y :=
    funext fun i => funext fun j => q.base_eq hy i j
  have hb : upperModel a η χ W v Y (t+clock a η X y) =
      h*(ratio a η χ X t y + change a η χ X t y • v) := by
    funext i j
    rw [upperModel,hu]
    simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    change h i j * _ + change a η χ X t y * h i j * _ = _
    ring
  dsimp only
  unfold error
  rw [hb,upperD,hu]
  exact ht.identity hn a η χ _ v i j


theorem error_disk (hc : Control a χ₀ N) (i : Channel) (j : Side) :
    Disk R ((2*η/r*(2/r))*(diagBound a χ₀ K/Real.sqrt r)*(N*bound a χ₀ K B C H η r))
      (fun y => error a η χ W (correctorVector a χ) (X+(y:Space)) (t+clock a η X y) i j) := by
  apply ((((disk_change q).mul (q.sector.disk_inv q.fit')).mul (q.leading i j)).mul
    (disk_defect q hc i j)).congr
  intro y hy
  rw [error_identity q hy]
  simp only [change]
  ring

end Mobile
end DelayedHopf
