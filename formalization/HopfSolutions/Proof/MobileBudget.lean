module

public import HopfSolutions.Proof.MobileResidual

/-! Polar bounds at fixed translated distance on a disk independent of that distance. -/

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

variable (q : Upper a η χ χ₀ K R B C H δ θ r A W X z t)
include q
open Hyperbolic

lemma upper_error (hv : ∀ i j, ‖v i j‖ ≤ L) (i : Channel) (j : Side) :
    Disk R (diagBound a χ₀ K/Real.sqrt r * (2*expense a χ₀ K B C H η r + (2*η/r)*L))
      (fun x => upperModel a η χ W v (X+(x:Space)) (t+clock a η X x) i j - diag a η χ X t i j x) := by
  have hk := (((disk_change q).mul (q.leading i j)).mul ((disk_const R (v i j)).mono le_rfl
    (hv i j)))
  apply ((q.error i j).add hk).mono le_rfl (show _ ≤ _ from le_of_eq (by ring))
    |>.congr
  intro y hy
  simp only [change,upperModel,base,diag,offset]
  ring

lemma leading_bound (hL : 0 < L) (hv : ∀ i j, ‖v i j‖ ≤ L) (N : ℝ) (i : Channel) (j : Side) :
    Disk R (capacity a χ₀ K B C H L N / Real.sqrt r * weight η r)
      (fun x => upperModel a η χ W v (X+(x:Space)) (t+clock a η X x) i j - diag a η χ X t i j x) := by
  let D := diagBound a χ₀ K
  let M := charge a χ₀ K B C H
  have hh : 2*D*(M+L) ≤ capacity a χ₀ K B C H L N :=
    (le_max_left ..).trans (le_max_right ..)
  have hr := q.sector.pos
  have hd : 0 < D := diagBound_pos a χ₀ q.inputs.cap
  have hp := weight_pos hr η
  apply (upper_error q hv i j).mono le_rfl
  apply le_trans (b := (2*D*(M+L))/Real.sqrt r * weight η r) _ (by gcongr)
  rw [show (2*D*(M+L))/Real.sqrt r * weight η r =
    D / Real.sqrt r * (2*(M * weight η r) + 2 * weight η r * L) by ring,mul_div_assoc 2 η]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (charge_le q.toTip) zero_le_two)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (weight_ratio q.ep q.er) zero_le_two) hL.le)) (by positivity)

lemma upper_bound (hL : 0 < L) (hv : ∀ i j, ‖v i j‖ ≤ L) (N : ℝ) (i : Channel) (j : Side) :
    Disk R (capacity a χ₀ K B C H L N / Real.sqrt r)
      (fun x => upperModel a η χ W v (X+(x:Space)) (t+clock a η X x) i j) := by
  let D := diagBound a χ₀ K
  have hr := q.sector.pos
  have hd : 0 < D := diagBound_pos a χ₀ q.inputs.cap
  have hh : D*(3+2*L) ≤ capacity a χ₀ K B C H L N := le_max_left ..
  apply ((upper_error q hv i j).add (q.leading i j)).congr
    (g := fun x => upperModel a η χ W v (X+(x:Space)) (t+clock a η X x) i j)
    (fun x _ => sub_add_cancel ..) |>.mono le_rfl
  apply le_trans _ (div_le_div_of_nonneg_right hh (Real.sqrt_nonneg _))
  rw [show D*(3+2*L)/Real.sqrt r = D/Real.sqrt r*(2*1+2*L)+ D/Real.sqrt r by ring]
  have he : 2*η/r ≤ 2 := (div_le_iff₀ hr).mpr (by linarith [q.er])
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left q.budget zero_le_two)
      (mul_le_mul_of_nonneg_right he hL.le)) (by positivity)) le_rfl


lemma residual_bound (hN : 0 < N) (hc : Control a χ₀ N) (L : ℝ) (i : Channel) (j : Side) :
    Disk R (capacity a χ₀ K B C H L N * η/r^2/Real.sqrt r * weight η r)
      (fun x => error a η χ W (correctorVector a χ) (X+(x:Space)) (t+clock a η X x) i j) := by
  let D := diagBound a χ₀ K
  let M := charge a χ₀ K B C H
  have hr := q.sector.pos
  have he := q.ep
  have hd : 0 < D := diagBound_pos a χ₀ q.inputs.cap
  have hp := weight_pos hr η
  have hh : 4*D*N*(2*M+4) ≤ capacity a χ₀ K B C H L N :=
    (le_max_right ..).trans (le_max_right ..)
  apply (error_disk q hc i j).mono le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh he.le) (sq_nonneg r))
    (Real.sqrt_nonneg _)) hp.le)
  calc
    _ ≤ 2*η/r*(2/r)*(D/Real.sqrt r)*(N*((2*M+4)*weight η r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bound_le q.toTip) hN.le)
        (by change 0 ≤ 2*η/r*(2/r)*(D/Real.sqrt r); positivity)
    _ = _ := by ring

end Mobile
end DelayedHopf
