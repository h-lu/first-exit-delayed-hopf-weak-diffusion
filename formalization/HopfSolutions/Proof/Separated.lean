module

public import HopfSolutions.Proof.Basic

/-! Length forces ordered, separated samples. No measurability of the subsets is needed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Geometry


variable {A B s v : ℝ} {E : Set ℝ}

def Samples (E : Set ℝ) (s : ℝ) (N : ℕ) : Prop :=
  ∃ p : ℕ → ℝ, (∀ i < N, p i ∈ E) ∧ ∀ i k, i < k → k < N → p i+s ≤ p k

lemma samples_of_length (hs : 0 < s) (N : ℕ) (hE : E ⊆ Icc A B)
    (hlen : 2*s*N < volume.real E) : Samples E s N := by
  induction N generalizing E with
  | zero => exact ⟨fun _ => 0,by simp,by simp⟩
  | succ n ih =>
    have hn : E.Nonempty := by
      by_contra! he
      rw [he,measureReal_empty] at hlen
      exact hlen.not_ge (by positivity)
    obtain ⟨x,hx,hx'⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right _ hs)
    let F := E ∩ Ici (x+s)
    have hu : E ⊆ F ∪ Icc (x-s) (x+s) := by
      intro y hy
      by_cases ht : x+s ≤ y
      · exact Or.inl ⟨hy,ht⟩
      have hl := csInf_le (show BddBelow E from ⟨A,fun _ h => (hE h).1⟩) hy
      exact Or.inr ⟨by linarith,le_of_not_ge ht⟩
    have hf : volume F ≠ ⊤ :=
      measure_ne_top_of_subset (inter_subset_left.trans hE) measure_Icc_lt_top.ne
    have hle := (measureReal_mono hu (measure_union_lt_top (lt_top_iff_ne_top.mpr hf)
      measure_Icc_lt_top).ne).trans (measureReal_union_le _ _)
    rw [Real.volume_real_Icc,max_eq_left (by linarith)] at hle
    obtain ⟨p,hp,hp'⟩ := ih (E := F) (inter_subset_left.trans hE) (by
      push_cast at hlen; linarith)
    refine ⟨fun i => Nat.casesOn (motive := fun _ => ℝ) i x p,?_,?_⟩
    · rintro (_|i) hi
      · exact hx
      · simpa using (hp i (Nat.lt_of_succ_lt_succ hi)).1
    rintro (_|i) (_|k) hik hk
    · omega
    · simpa using (hp k (Nat.lt_of_succ_lt_succ hk)).2
    · omega
    · simpa using hp' i k (Nat.lt_of_succ_lt_succ hik) (Nat.lt_of_succ_lt_succ hk)


variable {h : ℝ} {f : ℝ → ℝ} {N : ℕ}

lemma Samples.derivative (he : Samples E s (N*2)) (hs : 0 < s)
    (hf : ∀ x ∈ Ioo A B, DifferentiableAt ℝ f x)
    (hu : ∀ x ∈ E, x ∈ Ioo A B ∧ |f x - h| ≤ v) :
    Samples {x ∈ Ioo A B | |deriv f x - 0| ≤ 2*v/s} s N := by
  obtain ⟨p,hp,hsep⟩ := he
  have hpairs : ∀ i : ℕ, ∃ y : ℝ, i < N → y ∈ Ioo (p (2*i)) (p (2*i+1)) ∧
      y ∈ Ioo A B ∧ |deriv f y - 0| ≤ 2*v/s := by
    intro i
    by_cases hi : i < N
    · obtain ⟨h1,h2⟩ := hu _ (hp (2*i) (by omega))
      obtain ⟨h3,h4⟩ := hu _ (hp (2*i+1) (by omega))
      have ha := hsep (2*i) (2*i+1) (by omega) (by omega)
      have hb : p (2*i) < p (2*i+1) := by linarith
      have ht : Icc (p (2*i)) (p (2*i+1)) ⊆ Ioo A B :=
        fun y hy => ⟨h1.1.trans_le hy.1,hy.2.trans_lt h3.2⟩
      obtain ⟨y,hy,hd⟩ := exists_deriv_eq_slope f hb
        (fun y hy => (hf y (ht hy)).continuousAt.continuousWithinAt)
        (fun y hy => (hf y (ht (Ioo_subset_Icc_self hy))).differentiableWithinAt)
      refine ⟨y,fun _ => ⟨hy,ht (Ioo_subset_Icc_self hy),?_⟩⟩
      rw [sub_zero,hd,abs_div,abs_of_pos (sub_pos.mpr hb)]
      refine div_le_div₀ (by linarith [abs_nonneg (f (p (2*i)) - h)]) ?_ hs (by linarith)
      rw [abs_le] at h2 h4 ⊢
      constructor <;> linarith
    exact ⟨0,fun hi' => (hi hi').elim⟩
  choose y hy using hpairs
  refine ⟨y,fun i hi => (hy i hi).2,?_⟩
  intro i k hik hk
  have ht := hsep (2*i+1) (2*k) (by omega) (by omega)
  linarith [(hy i (hik.trans hk)).1.2,(hy k hk).1.1]

lemma Samples.small_derivative (j : ℕ) (he : Samples E s (2^j)) (hs : 0 < s)
    (hf : ∀ i : ℕ, ∀ x ∈ Ioo A B, DifferentiableAt ℝ (iteratedDeriv i f) x)
    (hu : ∀ x ∈ E, x ∈ Ioo A B ∧ |f x - h| ≤ v) (hh : j = 0 → h = 0) :
    ∃ y ∈ Ioo A B, |iteratedDeriv j f y| ≤ (2/s)^j * v := by
  induction j generalizing E f v h with
  | zero =>
    obtain ⟨p,hp,_⟩ := he
    obtain ⟨hn,hb⟩ := hu _ (hp 0 (by simp))
    exact ⟨p 0,hn,by simpa [hh rfl] using hb⟩
  | succ j ih =>
    rw [pow_succ] at he
    have he' := he.derivative hs (by simpa using hf 0) hu
    obtain ⟨y,hy,hb⟩ := ih (f := deriv f) (h := 0) (v := 2*v/s) he'
      (fun i => by rw [← iteratedDeriv_succ']; exact hf (i+1)) (fun _ hy => hy) (fun _ => rfl)
    rw [iteratedDeriv_succ',pow_succ, mul_assoc,div_mul_eq_mul_div]
    exact ⟨y,hy,hb⟩


def constant (c : ℝ) (d : ℕ) := (2*(4/c))*2^d

lemma local_length {c : ℝ} {d j : ℕ} (hc : c ∈ Ioc (0:ℝ) 1)
    (hj : j ∈ Icc 1 d) (hv : v ∈ Ioc (0:ℝ) c)
    (hf : ∀ i : ℕ, ∀ x ∈ Ioo A B, DifferentiableAt ℝ (iteratedDeriv i f) x)
    (hb : ∀ x ∈ Ioo A B, c ≤ |iteratedDeriv j f x|)
    (he : ∀ x ∈ E, x ∈ Ioo A B ∧ |f x - h| ≤ v) :
    volume.real E ≤ constant c d * v^((d:ℝ)⁻¹) := by
  have hc0 := hc.1
  have hv0 := hv.1
  have hd : 0 < d := hj.1.trans hj.2
  let r := v^((d:ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hv0 _
  have hr' : r ≤ 1 := Real.rpow_le_one hv0.le (hv.2.trans hc.2) (by positivity)
  have heq : r^d = v := Real.rpow_inv_natCast_pow hv0.le hd.ne'
  let s := 4/c*r
  have hs : 0 < s := by unfold s; positivity
  have hstep : (2/s)^j*v < c := by
    have hp : (2/s)*r = c/2 := by unfold s; field_simp; norm_num
    rw [← heq,← Nat.add_sub_of_le hj.2,pow_add,← mul_assoc,← mul_pow,hp]
    calc
      _ ≤ (c/2)^j := mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ hr.le hr')
      _ ≤ c/2 := by
        simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ c/2)
          (by linarith [hc.2]) hj.1
      _ < c := half_lt_self hc0
  by_contra! hu
  have hlen : 2*s*((2^j:ℕ):ℝ) < volume.real E := by
    refine lt_of_le_of_lt ?_ hu
    push_cast
    calc
      _ ≤ 2*s*2^d := by gcongr <;> first | exact hj.2 | norm_num
      _ = constant c d*r := by unfold constant s; ring
  obtain ⟨y,hy,ht⟩ := (samples_of_length hs (2^j)
    (fun x hx => Ioo_subset_Icc_self (he x hx).1) hlen).small_derivative
    j hs hf he (fun hz => False.elim ((Nat.ne_of_gt hj.1) hz))
  exact hstep.not_ge ((hb y hy).trans ht)

end Geometry
end DelayedHopf
