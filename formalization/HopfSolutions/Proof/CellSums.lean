module

public import HopfSolutions.Proof.RefinedParity
public import HopfSolutions.Proof.LinearEntrance

/-! Conversion of balanced Fourier cell bounds to the frozen section norms, with the full first moment in n. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Cells


open Initial
variable {a : Data} {η r b C D : ℝ} {t : ℂ} {n m : ℤ} {F G : Trace} {S : Set ℤ}

lemma E_single (hm : m ∈ offsets a η) (n : ℤ) (r : ℝ) :
    E a η r (n*N a η+m) ≤ decay r m := by
  rw [E_at hm,decay]
  exact div_le_self (Real.exp_pos _).le (one_le_pow₀ (by linarith [abs_nonneg (n:ℝ),abs_nonneg (m:ℝ)]))

lemma E_weight (hm : m ∈ offsets a η) (n : ℤ) (r : ℝ) :
    (1+|(n:ℝ)|)*E a η r (n*N a η+m) ≤ sqTail n*decay r m := by
  rw [E_at hm,decay,sqTail]
  have h₁ : (1+|(n:ℝ)|)^3 ≤ (1+|(n:ℝ)|+|(m:ℝ)|)^4 :=
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (abs_nonneg _)) 3).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg (n:ℝ),abs_nonneg (m:ℝ)]) (by decide))
  field_simp
  exact h₁

lemma strips {f g : ℤ → ℂ} (hf : StripBound (r/2) C f) (hr : 0 < r)
    (h : ∀ m, ‖g m-f m‖ ≤ D*decay r m) : StripBound (r/2) (C+D*Initial.mass r) g := by
  have hv := strip_of hr h
  let w (f : ℤ → ℂ) (m : ℤ) := Real.exp (r/2*|(m:ℝ)|)*‖f m‖
  have ha (m : ℤ) : w g m ≤ w f m + w (g-f) m := by
    unfold w
    rw [← mul_add,Pi.sub_apply,add_comm ‖f m‖]
    exact mul_le_mul_of_nonneg_left (by simpa using norm_add_le (g m-f m) (f m)) (Real.exp_pos _).le
  have hh : Summable (fun m => w f m+w (g-f) m) := hf.1.add hv.1
  have hs := hh.of_nonneg_of_le (fun m => by unfold w; positivity) ha
  exact ⟨hs,(hs.tsum_le_tsum ha hh).trans ((le_of_eq (hf.1.tsum_add hv.1)).trans (add_le_add hf.2 hv.2))⟩

def tailPart (a : Data) (η r : ℝ) (F : Trace) (t : ℂ) (S : Set ℤ) (n : ℤ) :=
  if n ∈ S then
    (1+|(n:ℝ)|)*∑ m ∈ offsets a η, Real.exp (r*|(m:ℝ)|)*‖band a η F t n m‖
  else 0

lemma tail_pos (a : Data) (η r : ℝ) (F : Trace) (t : ℂ) (S : Set ℤ) (n : ℤ) :
    0 ≤ tailPart a η r F t S n := by unfold tailPart; split <;> positivity

lemma tail_E (hr : 0 < r) (hC : 0 ≤ C)
    (hh : ∀ n ∈ S, ∀ m ∈ offsets a η, ‖F t (n*N a η+m)‖ ≤ C*E a η r (n*N a η+m)) :
    TailBound a η F t (r/2) (C*Initial.mass r*totalMass) S := by
  have hv := sqTail_sum.mul_left (C*Initial.mass r)
  have hm := mass_pos hr
  have hh' (n : ℤ) : tailPart a η (r/2) F t S n ≤ C*Initial.mass r*sqTail n := by
    have hp := sqTail_pos n
    unfold tailPart
    split_ifs with hn
    · rw [Finset.mul_sum]
      calc
        _ ≤ ∑ m ∈ offsets a η, C*sqTail n*decay (r/2) m := by
          apply Finset.sum_le_sum
          intro m h
          rw [band,ite_eq_left h,← half_decay]
          have he := mul_le_mul_of_nonneg_left (E_weight h n r) hC
          have hi := mul_le_mul_of_nonneg_left (hh n hn m h)
            (show 0 ≤ 1+|(n:ℝ)| by positivity)
          have hk : (1+|(n:ℝ)|)*‖F t (n*N a η+m)‖ ≤ C*sqTail n*decay r m := by linarith
          linarith only [mul_le_mul_of_nonneg_left hk (Real.exp_pos (r/2*|(m:ℝ)|)).le]
        _ ≤ _ := by
          rw [← Finset.mul_sum,mul_right_comm C (Initial.mass r)]
          exact mul_le_mul_of_nonneg_left ((decay_sum (half_pos hr)).sum_le_tsum _
            (fun _ _ => (decay_pos ..).le)) (by positivity)
    · positivity
  have hs := hv.of_nonneg_of_le (tail_pos a η (r/2) F t S) hh'
  exact ⟨hs,(hs.tsum_le_tsum hh' hv).trans_eq (tsum_mul_left)⟩


lemma tails (hf : TailBound a η F t (r/2) C S) (hr : 0 < r) (hd : 0 ≤ D)
    (hh : ∀ n ∈ S, ∀ m ∈ offsets a η,
      ‖G t (n*N a η+m)-F t (n*N a η+m)‖ ≤ D*E a η r (n*N a η+m)) :
    TailBound a η G t (r/2) (C+D*Initial.mass r*totalMass) S := by
  have hv := tail_E (a := a) (η := η) (F := G-F) (t := t) (S := S) hr hd hh
  let w := fun g => tailPart a η (r/2) g t S
  have ha (n : ℤ) : w G n ≤ w F n + w (G-F) n := by
    unfold w tailPart
    split_ifs with hn
    · rw [← mul_add,← Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro m hm
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      simp only [band,hm,ite_true,Pi.sub_apply]
      simpa [add_comm] using norm_add_le (F t (n*N a η+m)) (G t (n*N a η+m)-F t (n*N a η+m))
    · simp
  have hf' : Summable (w F) := hf.1
  have hv' : Summable (w (G-F)) := hv.1
  have hs := (hf'.add hv').of_nonneg_of_le (tail_pos a η (r/2) G t S) ha
  exact ⟨hs,(hs.tsum_le_tsum ha (hf'.add hv')).trans
    ((le_of_eq (hf'.tsum_add hv')).trans (add_le_add hf.2 hv.2))⟩

end Cells
end DelayedHopf
