module

public import HopfSolutions.Proof.EvenLin

/-! A Volterra inequality for the difference of two continuous representatives. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {w b : ℂ} {L U V : Spectrum} {x : ℝ} {n : ℤ}

lemma even_gap (hb : ‖b‖ = 1) (hx : x ∈ Below) (hn : Even n) :
    1-x ≤ ‖b*x-symbol n‖ := by
  rw [norm_sub_rev]
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [unit_mul hb hx.1]
  rcases eq_or_ne n 0 with rfl|hne
  · simp [symbol]
  rw [symbol,norm_sub_rev]
  linarith only [even_symbol (even_off hn hne)]

lemma even_divisor {u f : Modes} (hb : ‖b‖ = 1) (hx : x ∈ Below)
    (hp : ∀ n, Odd n → u n = 0)
    (he : ∀ n, Even n → (b*x-symbol n)*u n = b*f n) :
    (1-x)*‖u‖ ≤ ‖f‖ := by
  apply hasSum_le _ ((Arc.mass u).mul_left (1-x)) (Arc.mass f)
  intro n
  rcases Int.even_or_odd n with hn|hn
  · apply (mul_le_mul_of_nonneg_right (even_gap hb hx hn) (norm_nonneg _)).trans
    rw [← norm_mul,he n hn,norm_mul,hb,one_mul]
  rw [hp _ hn,norm_zero,mul_zero]
  exact norm_nonneg _

def total (U V : Spectrum) (x : ℝ) := ‖U x‖+‖V x‖
def cumulative (U V : Spectrum) (x : ℝ) := ∫ t in (0:ℝ)..x, total U V t

lemma convTime_norm (hl : ∀ y ∈ Span, ‖L y‖ ≤ 2) (hu : ContinuousOn U Below)
    (hx : x ∈ Below) : ‖convTime L U x‖ ≤ 2 * ∫ t in (0:ℝ)..x, ‖U t‖ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hx.1 (Eventually.of_forall
    fun v hv => ?_) ((below_int hu.norm hx).const_mul _)
  exact (mul_norm ..).trans (mul_le_mul_of_nonneg_right
    (hl _ (sub_mem (Ico_subset_Icc_self hx) ⟨hv.1.le,hv.2⟩)) (norm_nonneg _))

lemma rhs_zero_norm (hw : w ∈ zone) (i : Side) (hu : ContinuousOn U Below)
    (hv : ContinuousOn V Below) (hx : x ∈ Below) :
    ‖rhs w 0 0 i U V x‖ ≤ 2*cumulative U V x := by
  rw [rhs,zero_smul,zero_smul,zero_add,zero_add,cumulative]
  have ht : (∫ t in (0:ℝ)..x, total U V t) =
      (∫ t in (0:ℝ)..x, ‖U t‖) + ∫ t in (0:ℝ)..x, ‖V t‖ :=
    intervalIntegral.integral_add (below_int hu.norm hx) (below_int hv.norm hx)
  rw [ht,mul_add]
  exact norm_add_le_of_le
    (convTime_norm (fun _ hy => physicalK_norm hw .plus .minus hy) hu hx)
    (convTime_norm (fun _ hy => (cross_norm hw i hy).trans (by norm_num)) hv hx)

lemma homogeneous_bound (hw : w ∈ zone) (hn : ‖w‖ = 1)
    (s : System w 0 0 U V) (hx : x ∈ Interior) :
    (1-x)*total U V x ≤ 4*cumulative U V x := by
  have ht := Ioo_subset_Ico_self hx
  have hu := even_divisor (b := 1) (u := U x) (f := rhs w 0 0 .plus U V x)
    norm_one ht (fun n ho => (s.parity x ht n ho).1)
    (fun n h => by rw [one_mul,one_mul]; exact s.plus _ hx n h)
  have hv := even_divisor hn ht (fun n ho => (s.parity x ht n ho).2) (s.minus _ hx)
  have he : cumulative V U x = cumulative U V x := by
    simp only [cumulative,total,add_comm]
  have hb := hv.trans (rhs_zero_norm hw .minus s.v s.u ht)
  rw [he] at hb
  unfold total
  linarith only [hu.trans (rhs_zero_norm hw .plus s.u s.v ht),hb]

end EvenFlow
end DelayedHopf
