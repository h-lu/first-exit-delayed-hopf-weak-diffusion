module

public import HopfSolutions.Proof.FieldRegular

/-! Spatial disk estimate on the upper error polynomial, with the exact corrector at each phase. -/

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
variable {L N : ℝ} {U : ℝ → Quad}


def Control (a : Data) (χ₀ C : ℝ) :=
  ∀ χ, |χ| ≤ χ₀ → ∀ L ∈ Ioc (0:ℝ) 6, ∀ u : Quad, ‖u-1‖ ≤ L →
    ∀ e z : ℂ, ‖e‖ ≤ L → ‖z‖ ≤ L → ∀ i j,
      ‖defect a χ u (correctorVector a χ) e z i j‖ ≤ C*L

lemma Control.disk (hc : Control a χ₀ N) (hχ : |χ| ≤ χ₀) (hL : L ∈ Ioc 0 6)
    (hu : ∀ i j, Disk R L (fun x => U x i j - 1))
    (he : Disk R L f) (hz : Disk R L g) (i j) :
    Disk R (N*L) (fun x => defect a χ (U x) (correctorVector a χ) (f x) (g x) i j) := by
  unfold Disk at hu
  choose V hV hV' using hu
  obtain ⟨E,hE,hE'⟩ := he
  obtain ⟨Z,hZ,hZ'⟩ := hz
  let T (w : ℂ) : Quad := fun k l => V k l w + 1
  refine ⟨fun w => defect a χ (T w) (correctorVector a χ) (E w) (Z w) i j,?_ ,?_⟩
  · intro w hw
    have ht : ‖T w-1‖ ≤ L := by
      apply (pi_norm_le_iff_of_nonneg hL.1.le).mpr
      intro k
      apply (pi_norm_le_iff_of_nonneg hL.1.le).mpr
      intro l
      simpa only [T,Pi.sub_apply,Pi.one_apply,add_sub_cancel_right] using (hV k l w hw).2
    exact ⟨analytic_defect (U := T) (fun k l => (hV k l w hw).1.add analyticAt_const)
      (hE w hw).1 (hZ w hw).1 a χ _ i j,
      hc _ hχ L hL _ ht _ _ (hE w hw).2 (hZ w hw).2 i j⟩
  intro x hx
  have ht : T x = U x := by
    funext k l
    simp only [T,hV' k l x hx,sub_add_cancel]
  simp only [ht,hE' x hx,hZ' x hx]

def ratio (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) (y : ℝ) : Quad :=
  fun i j => Complex.exp (advance a η χ X t i j y)

def change (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) (y : ℝ) :=
  (η:ℂ)/gapShift a η χ X t y

def bound (a : Data) (χ₀ K B C H η r : ℝ) :=
  2*expense a χ₀ K B C H η r + 2*η/r + 2*r

def error (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad) (X : Space) (t : ℂ)
    (i : Channel) (j : Side) :=
  let b := upperModel a η χ W v X t
  upperD a η χ W v X t i j - F a χ b i j - η*G a χ b i j

variable (q : Tip a η χ χ₀ K R₀ B C H δ θ r R A W X z t)
include q

open Hyperbolic

lemma fee_nn : 0 ≤ expense a χ₀ K B C H η r := by
  have := q.inputs.cap
  have := q.small.cf
  have := q.small.log
  have := q.ep
  have := q.sector.pos
  have := (abs_nonneg _).trans q.phase
  have := (abs_nonneg _).trans q.gamma
  have := cube_pos q.sector.pos
  have := cube_pos (by norm_num : 0 < (4:ℝ))
  unfold expense fee
  positivity

lemma bounds : bound a χ₀ K B C H η r ∈ Ioc 0 6 ∧
    2*expense a χ₀ K B C H η r ≤ bound a χ₀ K B C H η r ∧
    2*η/r ≤ bound a χ₀ K B C H η r ∧ 2*r ≤ bound a χ₀ K B C H η r := by
  have hh : 2*η/r ≤ 2 := (div_le_iff₀ q.sector.pos).mpr (by linarith [q.er])
  have he : 0 < 2*η/r := by have := q.ep; have := q.sector.pos; positivity
  have hl := fee_nn q
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> unfold bound <;>
    linarith [q.budget,q.small.one,q.sector.pos]


lemma disk_change : Disk R (2*η/r) (change a η χ X t) := by
  have hh := (q.sector.disk_inv q.fit').scale (η:ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg q.ep.le] at hh
  apply (hh.mono le_rfl (show η*(2/r) ≤ 2*η/r from le_of_eq (by ring))).congr
  intro y _
  exact (div_eq_mul_inv ..).symm

lemma disk_defect (hc : Control a χ₀ N) (i : Channel) (j : Side) :
    Disk R (N*bound a χ₀ K B C H η r)
      (fun y => defect a χ (ratio a η χ X t y) (correctorVector a χ)
        (change a η χ X t y) (gapShift a η χ X t y) i j) := by
  obtain ⟨hL,h₁,h₂,h₃⟩ := bounds q
  exact hc.disk q.phase hL
    (fun i j => (exp_error (q.advanced i j) q.budget).mono le_rfl h₁)
    ((disk_change q).mono le_rfl h₂) ((q.sector.disk_norm q.fit').mono le_rfl h₃) i j

lemma error_identity (hy : |y| ≤ R) (v : Quad) (i : Channel) (j : Side) :
    let d := gapShift a η χ X t y
    error a η χ W v (X+(y:Space)) t i j =
      η/d^2 * diag a η χ X t i j y *
        defect a χ (ratio a η χ X t y) v (change a η χ X t y) d i j := by
  let d := gapShift a η χ X t y
  let Y := X+(y:Space)
  let h := diagonal a η χ Y d
  have hn : d ≠ 0 := Complex.slitPlane_ne_zero (q.sector.safe (q.fit'.real_le hy)).1
  have ht : Diag h d :=
    fun i j => diag_pair a η χ Y j (q.inputs.nonzero (hy.trans q.span) j) hn i
  have hu : extended a W Y (shiftedArg a η χ Y t) = h * ratio a η χ X t y :=
    funext fun i => funext fun j => q.base_eq hy i j
  have hb : upperModel a η χ W v Y t =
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
      (fun y => error a η χ W (correctorVector a χ) (X+(y:Space)) t i j) := by
  apply ((((disk_change q).mul (q.sector.disk_inv q.fit')).mul (q.leading i j)).mul
    (disk_defect q hc i j)).congr
  intro y hy
  rw [error_identity q hy]
  simp only [change]
  ring

end Field
end DelayedHopf
