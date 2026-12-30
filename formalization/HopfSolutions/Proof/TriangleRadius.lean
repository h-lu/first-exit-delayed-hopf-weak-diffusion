module

public import HopfSolutions.Proof.PoleCone

/-! Spatial radius in (4.3), including differentiation across the transition at the pole abscissa. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Passage

variable {a : Data} {b : Setup} {B η χ χ₀ x y s r : ℝ} {F : Frame} {X : Space} {z v : ℂ}

def spare (x : ℝ) := Real.rpow (max x 0) (5/4)

lemma spare_nn (x : ℝ) : 0 ≤ spare x := Real.rpow_nonneg (le_max_right ..) _

lemma spare_mono : Monotone spare := fun _ _ h =>
  Real.rpow_le_rpow (le_max_right ..) (max_le_max h le_rfl) (by norm_num)

lemma spare_deriv (x : ℝ) : ∃ d ≥ (0:ℝ), HasDerivAt spare d x := by
  have hh : HasDerivAt (fun s : ℝ => s ^ (5/4:ℝ)) ((5/4:ℝ) * x ^ ((5/4:ℝ)-1)) x :=
    Real.hasDerivAt_rpow_const (Or.inr (by norm_num))
  rcases lt_trichotomy x 0 with h|h|h
  · refine ⟨0,le_rfl,(hasDerivAt_const _ (spare 0)).congr_of_eventuallyEq ?_⟩
    filter_upwards [ge_mem_nhds h] with s hs
    simp [spare,max_eq_right hs]
  · subst x
    have hl : HasDerivWithinAt spare 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const ..).congr
        (f := fun _ => spare 0) (fun s hs => by simp [spare,max_eq_right (mem_Iic.mp hs)]) rfl
    have hr : HasDerivWithinAt spare 0 (Ici 0) 0 := by
      norm_num [Real.zero_rpow] at hh
      exact hh.hasDerivWithinAt.congr (fun s hs => by simp [spare,max_eq_left (mem_Ici.mp hs)])
        (by simp [spare])
    exact ⟨0,le_rfl,(hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)⟩
  refine ⟨_,by positivity,hh.congr_of_eventuallyEq ?_⟩
  filter_upwards [le_mem_nhds h] with s hs
  simp [spare,max_eq_left hs]

lemma rad_deriv (F : Frame) (η x : ℝ) (hk : 0 ≤ b.κ) :
    ∃ d ≤ -(b.Rstar * η), HasDerivAt (F.rad b η) d x := by
  have hr := ((hasDerivAt_id' x).const_sub (1+F.right)).const_mul (b.Rstar*η)
  unfold Frame.rad
  cases F.center with
  | none =>
    exact ⟨_,by simp,hr.add_const 0⟩
  | some T =>
    obtain ⟨d,hd,h⟩ := spare_deriv (T-x)
    exact ⟨_,by nlinarith [mul_nonneg hk hd],hr.add ((h.comp x
      ((hasDerivAt_id' x).const_sub T)).const_mul b.κ)⟩

lemma rad_cont (F : Frame) (b : Setup) (η : ℝ) : Continuous (F.rad b η) := by
  unfold Frame.rad
  cases F.center with
  | none => dsimp; fun_prop
  | some T =>
    exact Continuous.add (by fun_prop) (continuous_const.mul
      ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 5/4)).comp
        ((continuous_const.sub continuous_id).max continuous_const)))

lemma rad_lower (F : Frame) (hR : 0 < b.Rstar) (he : 0 < η) (hk : 0 ≤ b.κ)
    (hx : x ≤ F.right) : b.Rstar*η ≤ F.rad b η x := by
  unfold Frame.rad
  apply le_add_of_le_of_nonneg
  · exact le_mul_of_one_le_right (by positivity) (by linarith)
  cases F.center with
  | none => exact le_rfl
  | some T => exact mul_nonneg hk (spare_nn _)

lemma rad_drop (F : Frame) (b : Setup) (η : ℝ) (hk : 0 ≤ b.κ)
    (h : x ≤ y) : F.rad b η y + b.Rstar*η*(y-x) ≤ F.rad b η x := by
  unfold Frame.rad
  cases F.center with
  | none => dsimp; linarith
  | some T =>
    change _ + b.κ*spare (T-y) + _ ≤ _ + b.κ*spare (T-x)
    linarith [mul_le_mul_of_nonneg_left (spare_mono (sub_le_sub_left h T)) hk]

end Passage
end DelayedHopf
