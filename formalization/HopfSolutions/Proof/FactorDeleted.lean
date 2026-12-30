module

public import HopfSolutions.Proof.FactorCenter

/-! Measurability and total length of the projected open intervals around the zero list. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Factor

open Metric

variable {a : Data} {b : Setup} {η χ χ₀ B K M A s t r R v u x y ε δ : ℝ}
variable {z w c : ℂ} {f g G : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {m n d : ℕ}
variable {e p : ℕ → ℝ} {U : ℕ → Trajectory} {u₀ : Trajectory}

def interval (η x : ℝ) := {X : Space | ∃ y : ℝ, (y:Space) = X ∧ |y-x| < 2*η}

lemma interval_meas (η x : ℝ) : MeasurableSet (interval η x) := by
  have he : interval η x = (fun y : ℝ => (y:Space)) '' ball x (2*η) := by
    ext X
    simp only [interval,mem_ofPred,mem_image,mem_ball,Real.dist_eq,and_comm]
  have ho : IsOpenMap (fun y : ℝ => (y:Space)) := QuotientAddGroup.isOpenMap_coe
  rw [he]
  exact (ho _ isOpen_ball).measurableSet

lemma interval_length (he : 0 < η) (hs : 4*η ≤ 2*π) (x : ℝ) :
    2*π * dx.real (interval η x) ≤ 4*η := by
  rw [Clock.projected_length (interval_meas η x) (x-2*η)]
  have hi : {y : ℝ | (y:Space) ∈ interval η x ∧ y ∈ Ioc (x-2*η) (x-2*η+2*π)}
      ⊆ Ioc (x-2*η) (x+2*η) := by
    rintro y ⟨⟨z,hz,hu⟩,hy⟩
    rw [abs_lt] at hu
    have hz' : z ∈ Ioc (x-2*η) (x-2*η+2*π) := ⟨by linarith,by linarith⟩
    have hzy := (AddCircle.coe_eq_coe_iff_of_mem_Ioc hz' hy).mp hz
    exact ⟨hy.1,by linarith⟩
  refine (measureReal_mono hi measure_Ioc_lt_top.ne).trans ?_
  rw [Real.volume_real_Ioc]
  exact max_le (by linarith) (by positivity)

lemma omitted_eq (D : Cover) (η : ℝ) :
    omitted η D = ⋃ i, ⋃ j, interval η ((D.disk i).Z j).re := by
  ext X
  simp only [omitted,mem_ofPred,mem_iUnion,interval]

lemma omitted_meas (D : Cover) (η : ℝ) : MeasurableSet (omitted η D) := by
  rw [omitted_eq]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => interval_meas _ _

lemma omitted_length (he : 0 < η) (hs : 4*η ≤ 2*π) {D : Cover}
    (hm : D.m ≤ m) (hd : ∀ i, (D.disk i).k ≤ d) :
    2*π * dx.real (omitted η D) ≤ (m*d*4:ℝ)*η := by
  have hu {ι : Type} [Fintype ι] (A : ι → Set Space) {K : ℝ}
      (h : ∀ i, 2*π * dx.real (A i) ≤ K) :
      2*π * dx.real (⋃ i, A i) ≤ Fintype.card ι * K := by
    refine (mul_le_mul_of_nonneg_left (measureReal_iUnion_fintype_le A) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [omitted_eq]
  have hv (i : Fin D.m) : 2*π * dx.real (⋃ j, interval η ((D.disk i).Z j).re) ≤
      d * (4*η) := by
    apply (hu _ (fun _ => interval_length he hs _)).trans
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd i) (by positivity)
  refine (hu _ hv).trans ?_
  rw [Fintype.card_fin,mul_assoc (m:ℝ),mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)

lemma omitted_empty {D : Cover} (hd : ∀ i, (D.disk i).k = 0) :
    omitted η D = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro _ ⟨i,j,-⟩
  exact (hd i).not_gt (Nat.zero_le j.val |>.trans_lt j.isLt)

end Factor
end DelayedHopf
