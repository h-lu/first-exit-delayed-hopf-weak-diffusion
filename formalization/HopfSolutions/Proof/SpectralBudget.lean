module

public import HopfSolutions.Proof.TrackCandidate

/-! Absolute first angular moments by finite sums. The factor s will be a power of a Taylor radius. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spectral

open Tracks Cells Wiener

variable {a : Data} {η r s t b A B C D R L : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j n : ℤ} {m k d : ℕ} {w z : ℂ} {F : Trace}

def Estimate (s : ℝ) (f : ℤ → ℂ) (A : ℝ) : Prop :=
  ∀ S : Finset ℤ, ∑ n ∈ S, freq n * ‖f n‖ * s ≤ A

lemma Estimate.nonneg (hf : Estimate s f A) : 0 ≤ A := by simpa using hf ∅

lemma Estimate.le (hf : Estimate s f A) (h : A ≤ B) : Estimate s f B :=
  fun S => (hf S).trans h

lemma Estimate.mono (hf : Estimate s f A)
    (h : ∀ n, ‖g n‖ * t ≤ ‖f n‖ * s) : Estimate t g A := by
  intro S
  apply le_trans _ (hf S)
  exact Finset.sum_le_sum (fun n _ => by
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h n) (freq_pos _).le)

lemma Estimate.bound (hp : Summable p) (ha : (∑' n, p n) ≤ A) (hs : 0 ≤ s)
    (h : ∀ n, freq n * ‖f n‖ * s ≤ p n) : Estimate s f A := by
  intro S
  exact (Finset.sum_le_sum (fun n _ => h n)).trans ((hp.sum_le_tsum S
    (fun n _ => (mul_nonneg (mul_nonneg (freq_pos _).le (norm_nonneg _)) hs).trans (h n))).trans ha)

lemma Estimate.hasSum (hp : HasSum p A) (hs : 0 ≤ s)
    (h : ∀ n, freq n * ‖f n‖ * s ≤ p n) : Estimate s f A :=
  .bound hp.summable hp.tsum_eq.le hs h

lemma Estimate.sum (hf : Estimate s f A) (hs : 0 ≤ s) :
    Summable (fun n => freq n * ‖f n‖ * s) :=
  summable_of_sum_le (fun _ => mul_nonneg (mul_nonneg (freq_pos _).le (norm_nonneg _)) hs) hf

lemma Estimate.total (hf : Estimate s f A) (hs : 0 ≤ s) :
    (∑' n, freq n * ‖f n‖ * s) ≤ A :=
  hasSum_le_of_sum_le (hf.sum hs).hasSum hf

lemma Estimate.summed (hf : Estimate s f A) (hs : 0 < s) : Summable f := by
  apply Summable.of_norm
  have hu := (hf.sum hs.le).div_const s
  apply hu.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  rw [mul_div_cancel_right₀ _ hs.ne']
  exact le_mul_of_one_le_left (norm_nonneg _) (freq_one _)

lemma Estimate.scale (hf : Estimate s f A) (hb : 0 ≤ b) : Estimate (s*b) f (A*b) := by
  intro S
  simpa only [Finset.sum_mul,mul_assoc] using mul_le_mul_of_nonneg_right (hf S) hb

lemma Estimate.smul (hf : Estimate s f A) (w : ℂ) : Estimate s (w • f) (‖w‖*A) := by
  intro S
  apply le_trans _ (mul_le_mul_of_nonneg_left (hf S) (norm_nonneg w))
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl (fun n _ => by rw [Pi.smul_apply,smul_eq_mul,norm_mul]; ring))

lemma Estimate.add (hf : Estimate s f A) (hg : Estimate s g B) (hs : 0 ≤ s) :
    Estimate s (f+g) (A+B) := by
  intro S
  apply le_trans _ (add_le_add (hf S) (hg S))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun n _ => by
    rw [← add_mul,← mul_add]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_add_le ..) (freq_pos n).le) hs)

lemma Estimate.sub (hf : Estimate s f A) (hg : Estimate s g B) (hs : 0 ≤ s) :
    Estimate s (f-g) (A+B) := by
  rw [sub_eq_add_neg]
  exact hf.add (hg.mono (fun n => by simp)) hs

lemma zero (s : ℝ) : Estimate s 0 0 := fun _ => by simp


lemma Estimate.finset {ι : Type*} (S : Finset ι) {u : ι → ℤ → ℂ} {p : ι → ℝ}
    (hs : 0 ≤ s) (h : ∀ j ∈ S, Estimate s (u j) (p j)) :
    Estimate s (∑ j ∈ S, u j) (∑ j ∈ S, p j) := by
  induction S using Finset.induction_on with
  | empty => simpa using zero s
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx,Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))) hs

lemma Estimate.series {ι : Type*} {u : ι → ℤ → ℂ} {p : ι → ℝ}
    (hu : ∀ n, HasSum (fun j => u j n) (f n)) (hp : HasSum p A)
    (hs : 0 ≤ s) (h : ∀ j, Estimate s (u j) (p j)) :
    Estimate s f A := by
  intro S
  have ht : Tendsto (fun T : Finset ι => ∑ n ∈ S, freq n * ‖(∑ j ∈ T, u j) n‖ * s)
      atTop (𝓝 (∑ n ∈ S, freq n * ‖f n‖ * s)) := by
    apply tendsto_finsetSum
    intro n _
    simp only [Finset.sum_apply]
    exact ((hu n).norm.const_mul _).mul_const _
  exact le_of_tendsto_of_tendsto ht hp
    (Eventually.of_forall (fun T => Estimate.finset T hs (fun j _ => h j) S))

lemma freq_mul (i j : ℤ) : freq (i+j) ≤ freq i * freq j := by
  unfold freq
  rw [Int.cast_add]
  nlinarith [abs_add_le (i:ℝ) (j:ℝ),mul_nonneg (abs_nonneg (i:ℝ)) (abs_nonneg (j:ℝ))]

lemma Estimate.conv (hf : Estimate s f A) (hg : Estimate t g B) (hs : 0 < s) (ht : 0 < t) :
    Estimate (s*t) (conv f g) (A*B) := by
  let p := fun n => freq n * ‖f n‖ * s
  let q := fun n => freq n * ‖g n‖ * t
  have hp : 0 ≤ p := fun n => mul_nonneg (mul_nonneg (freq_pos n).le (norm_nonneg _)) hs.le
  have hq : 0 ≤ q := fun n => mul_nonneg (mul_nonneg (freq_pos n).le (norm_nonneg _)) ht.le
  have hh := major_sum (hf.sum hs.le) (hg.sum ht.le) hp hq
  apply Estimate.bound hh.summable (hh.tsum_eq.le.trans
    (mul_le_mul (hf.total hs.le) (hg.total ht.le) (tsum_nonneg hq) hf.nonneg)) (mul_pos hs ht).le
  intro n
  have he := conv_major (hf.summed hs) (hg.summed ht)
    (show Summable (fun n => freq n * ‖f n‖) from by
      simpa [hs.ne'] using (hf.sum hs.le).div_const s)
    (show Summable (fun n => freq n * ‖g n‖) from by
      simpa [ht.ne'] using (hg.sum ht.le).div_const t)
    (fun n => (freq_pos n).le) freq_mul (fun _ => le_rfl) (fun _ => le_rfl) n
  apply (mul_le_mul_of_nonneg_right he (mul_pos hs ht).le).trans_eq
  unfold major
  rw [← tsum_mul_right]
  exact tsum_congr fun _ => by ring

end Spectral
end DelayedHopf
