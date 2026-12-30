module

public import HopfSolutions.Proof.FastIntegral

/-! Forward and terminal Duhamel bounds in the polynomial norm. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Fast

open Tracks Passage Spectral
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s t T A M D : ℝ}
variable {z c : ℂ} {I : Set ℝ} {i : Channel} {X : Space} {m d : ℕ} {n : ℤ}
variable {J P Q : Jet} {U V W : ℝ → Jet} {p q : ℤ → ℝ}

variable {q₀ : Channel → ℤ → ℂ} {S : Finset ℤ}

lemma charge_nn (hk : 0 ≤ K) (ht : 0 ≤ T) : 0 ≤ charge K T := by
  unfold charge forward
  positivity

lemma Heat.response_fwd (h : Heat q₀ K) (hr : 0 ≤ r) (ht : t ∈ Icc 0 T)
    (hc : Coherent (Icc 0 T) U) (hb : ∀ s ∈ Icc 0 T, Control m r (fun _ => 1) (U s) A)
    (hS : ∀ n ∈ S, n ≠ 0) (i) :
    (∑ n ∈ S, freq n * pnorm m r (response T q₀ U t i n)) ≤ forward K T * A := by
  have hk := zero_le_one.trans h.one
  have ha := (hb t ht i).nn
  apply le_trans _ (mul_le_mul_of_nonneg_right (weight_cost hk ht) ha)
  rw [← intervalIntegral.integral_mul_const]
  refine response_sum (hc.mono (Icc_subset_Icc_right ht.2)) ht.1
    (fun n hn => Or.inl ⟨ite_eq_right (hS n hn),rfl⟩) hr ((weight_int K t).mul_const A) ?_
  intro s hs
  exact envelope_sum hr (hb s ⟨hs.1.le,hs.2.le.trans ht.2⟩) (weight_nn hk hs.2.le)
    (fun n hn => h.forward_le i (hS n hn) hs.2)

lemma Heat.response_back (h : Heat q₀ K) (hr : 0 ≤ r) (ht : t ∈ Icc 0 T)
    (hc : Coherent (Icc 0 T) U) (hb : ∀ s ∈ Icc 0 T, Control m r (fun _ => 1) (U s) A)
    (i) : freq 0 * pnorm m r (response T q₀ U t i 0) ≤ T * A := by
  have ha := (hb t ht i).nn
  have h₀ : (∫ _ in t..T, A) ≤ T*A := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ ht.1) ha
  apply le_trans _ h₀
  rw [← Finset.sum_singleton (f := fun n => freq n * pnorm m r (response T q₀ U t i n)) 0]
  refine response_sum (hc.mono (Icc_subset_Icc_left ht.1)) ht.2
    (fun n hn => Or.inr ⟨by simp [start,Finset.mem_singleton.mp hn],rfl⟩)
    hr intervalIntegrable_const ?_
  intro s hs
  rw [← one_mul A]
  apply envelope_sum hr (hb s ⟨ht.1.trans hs.1.le,hs.2.le⟩) zero_le_one
  intro n hn
  simpa [Finset.mem_singleton.mp hn,freq] using h.back_le i hs.1.le

lemma Heat.response_control (h : Heat q₀ K) (hr : 0 ≤ r) (ht : t ∈ Icc 0 T)
    (hc : Coherent (Icc 0 T) U) (hb : ∀ s ∈ Icc 0 T, Control m r (fun _ => 1) (U s) A) :
    Control m r freq (response T q₀ U t) (charge K T * A) := by
  intro i S
  simp only [line,charge,add_mul]
  by_cases hz : (0:ℤ) ∈ S
  · rw [← Finset.sum_erase_add _ _ hz]
    exact add_le_add (h.response_fwd hr ht hc hb (fun _ hn => (Finset.mem_erase.mp hn).1) i)
      (h.response_back hr ht hc hb i)
  exact (h.response_fwd hr ht hc hb (fun _ hn => ne_of_mem_of_not_mem hn hz) i).trans
    (le_add_of_nonneg_right (mul_nonneg (ht.1.trans ht.2) (hb t ht i).nn))


def datum (P : Jet) : Jet := fun i n d => if n = 0 then 0 else P i n d

def homogeneous (T : ℝ) (q₀ : Channel → ℤ → ℂ) (P : Jet) (t : ℝ) : Jet :=
  fun i n d => Tracks.kernel (q₀ i n) t (start T n)*datum P i n d

lemma Heat.initial_control (h : Heat q₀ K) (hr : 0 ≤ r) (ht : t ∈ Icc 0 T)
    (hp : Control m r freq P A) : Control m r freq (homogeneous T q₀ P t) A := by
  intro i S
  apply le_trans _ (hp i S)
  refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
    (pnorm_le hr (fun d _ => ?_)) (freq_pos n).le
  simp only [line,homogeneous,datum,start]
  split
  · simp
  next hn =>
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Tracks.kernel_bound (h.stable i n hn) ht.1)

lemma cut_control (hr : 0 ≤ r) (hp : Control m r freq P A) :
    Budget m r A (truncate m P) := by
  refine ⟨fun i n d hd => by simp [truncate,not_le.mpr hd],fun i S => ?_⟩
  apply le_trans _ (hp i S)
  refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
    (pnorm_le hr (fun d hd => ?_)) (freq_pos n).le
  simp [line,truncate,hd]

def propagate (m : ℕ) (T : ℝ) (q₀ : Channel → ℤ → ℂ) (P : Jet) (U : ℝ → Jet)
    (t : ℝ) : Jet :=
  truncate m (homogeneous T q₀ P t + response T q₀ U t)

lemma Heat.propagate_bound (h : Heat q₀ K) (hr : 0 ≤ r) (ht : t ∈ Icc 0 T)
    (hp : Control m r freq P B) (hc : Coherent (Icc 0 T) U)
    (hb : ∀ s ∈ Icc 0 T, Control m r (fun _ => 1) (U s) A) :
    Budget m r (B+charge K T*A) (propagate m T q₀ P U t) :=
  cut_control hr (add_control hr freq_one (h.initial_control hr ht hp)
    (h.response_control hr ht hc hb))

end Fast
end DelayedHopf
