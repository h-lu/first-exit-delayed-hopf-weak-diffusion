module

public import HopfSolutions.Proof.Distances

/-! From pointwise majorants to the frozen strip and tail norms, including all offsets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Initial


variable {r C : ℝ}

def mass (r : ℝ) := ∑' j : ℤ, decay (r/2) j
def firstMass (r : ℝ) := ∑' j : ℤ, (1+|(j:ℝ)|)*decay r j

lemma decay_sum (hr : 0 < r) : Summable (decay r) := by
  unfold decay
  simpa only [pow_zero,one_mul] using exp_moment hr 0

lemma first_sum (hr : 0 < r) : Summable (fun j : ℤ => (1+|(j:ℝ)|)*decay r j) := by
  simpa only [decay,pow_one,add_mul,one_mul] using (decay_sum hr).add (exp_moment hr 1)

lemma mass_pos (hr : 0 < r) : 0 < mass r :=
  (decay_sum (half_pos hr)).tsum_pos (fun _ => (decay_pos _ _).le) 0 (decay_pos _ _)

lemma first_pos (hr : 0 < r) : 0 < firstMass r := by
  apply (first_sum hr).tsum_pos (fun j => mul_nonneg (by positivity) (decay_pos _ _).le) 0
  simp

lemma half_decay (r : ℝ) (m : ℤ) :
    Real.exp (r/2*|(m:ℝ)|) * decay r m = decay (r/2) m := by
  unfold decay
  rw [← Real.exp_add]
  congr 1
  ring

lemma strip_of (hr : 0 < r) {h : ℤ → ℂ} (hh : ∀ j, ‖h j‖ ≤ C*decay r j) :
    StripBound (r/2) (C * mass r) h := by
  let v (j : ℤ) := Real.exp (r/2*|(j:ℝ)|)*‖h j‖
  have hs := (decay_sum (half_pos hr)).mul_left C
  have hp : ∀ j, v j ≤ C * decay (r/2) j := by
    intro j
    unfold v
    rw [← half_decay,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hh j) (Real.exp_pos _).le
  have hv : Summable v := hs.of_nonneg_of_le (fun j => by unfold v; positivity) hp
  exact ⟨hv,(hv.tsum_le_tsum hp hs).trans_eq (tsum_mul_left)⟩

lemma tail_of {a : Data} {η : ℝ} {F : Trace} {z : ℂ} {S : Set ℤ}
    (hr : 0 < r) (hc : 0 ≤ C)
    (hh : ∀ n ∈ S, ∀ m ∈ offsets a η, ‖F z (n*N a η+m)‖ ≤ C*(decay r n*decay r m)) :
    TailBound a η F z (r/2) (C * mass r * firstMass r) S := by
  let v (n : ℤ) := if n ∈ S then
      (1+|(n:ℝ)|) * ∑ m ∈ offsets a η, Real.exp (r/2*|(m:ℝ)|) * ‖band a η F z n m‖
    else 0
  have hp : ∀ n, 0 ≤ v n := by
    intro n
    unfold v
    split <;> positivity
  have hs := (first_sum hr).mul_left (C*mass r)
  have hu : ∀ n, v n ≤ C*mass r*((1+|(n:ℝ)|)*decay r n) := by
    intro n
    have := mass_pos hr
    have := decay_pos r n
    unfold v
    split_ifs with hn
    · rw [show C*mass r*((1+|(n:ℝ)|)*decay r n) =
          (1+|(n:ℝ)|)*(C*decay r n*mass r) by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∑ m ∈ offsets a η, C*decay r n*decay (r/2) m := by
          apply Finset.sum_le_sum
          intro m hm
          rw [band,ite_eq_left hm,← half_decay,mul_left_comm (C*decay r n),mul_assoc C]
          exact mul_le_mul_of_nonneg_left (hh n hn m hm) (Real.exp_pos _).le
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left ((decay_sum (half_pos hr)).sum_le_tsum _
            (fun _ _ => (decay_pos _ _).le)) (by positivity)
    · positivity
  have hv : Summable v := hs.of_nonneg_of_le hp hu
  exact ⟨hv,(hv.tsum_le_tsum hu hs).trans_eq (tsum_mul_left)⟩

end Initial
end DelayedHopf
