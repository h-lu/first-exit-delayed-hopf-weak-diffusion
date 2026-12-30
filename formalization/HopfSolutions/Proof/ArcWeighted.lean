module

public import HopfSolutions.Proof.ArcGrowth

/-! The global contraction constant comes from the exact Dirichlet moment of order 7/4. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {K x D : ℝ} {p : Plane}

def costs (p : Plane) := pow7 p.1 + pow7 p.2 + pow7 (part p)
lemma costs_int : Integrable costs dir := by
  apply dir_int
  have := pow7_cont
  unfold costs part
  fun_prop

lemma pow7_integral : (∫ t, pow7 (t^2) ∂unit) = 2/9 := by
  have he : (∫ t, pow7 (t^2) ∂unit) = ∫ t, t^(7/2:ℝ) ∂unit := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    unfold pow7
    rw [← Real.rpow_natCast_mul ht.1.le]
    norm_num
  rw [he,← integral_unit,integral_rpow (Or.inl (by norm_num)),Real.one_rpow,
    Real.zero_rpow (by norm_num)]
  norm_num

lemma costs_integral : (∫ p, costs p ∂dir) = 2/3 := by
  have h₁ := dir_int (f := fun p => pow7 p.1) (pow7_cont.comp continuous_fst).continuousOn
  have h₂ := dir_int (f := fun p => pow7 p.2) (pow7_cont.comp continuous_snd).continuousOn
  have h₃ := dir_int (f := fun p => pow7 (part p)) (pow7_cont.comp
    (show Continuous part by unfold part; fun_prop)).continuousOn
  unfold costs
  rw [integral_add (show Integrable (fun p : Plane => pow7 p.1+pow7 p.2) dir from h₁.add h₂) h₃,
    integral_add h₁ h₂,first_law pow7_cont.continuousOn,second_law pow7_cont.continuousOn,
    third_law pow7_cont.continuousOn,pow7_integral]
  norm_num

def Near (K D : ℝ) (A B : Spectrum) :=
  ∀ x ∈ Icc (0:ℝ) 1, ‖A x-B x‖ ≤ D*weight K x

lemma slot_est {A B C E : Spectrum} {t a b : ℝ}
    (ha : Growth K A) (hb : Growth K B) (hc : Near K D C E)
    (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hu : a ∈ Icc (0:ℝ) 1) (hv : b ∈ Icc (0:ℝ) 1) (he : a+b+t = 1) :
    ‖mul (mul (A (a*x)) (B (b*x))) (C (t*x) - E (t*x))‖ ≤
      (2.1^2*D*weight K x)*pow7 t := by
  have h₁ := ha _ (in_time hx hu)
  have h₂ := hb _ (in_time hx hv)
  have hm := (mul_norm ..).trans (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))
  apply (mul_norm ..).trans
  apply (mul_le_mul hm (hc _ (in_time hx ht)) (norm_nonneg _) (by positivity)).trans_eq
  have he' : Real.exp (K*(a*x))*Real.exp (K*(b*x))*Real.exp (K*(t*x)) =
      Real.exp (K*x) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    linear_combination K*x*he
  unfold weight pow7
  rw [Real.mul_rpow ht.1 hx.1,← he']
  ring

lemma tri_diff (a b c u v t : Modes) : mul (mul a b) c - mul (mul u v) t =
    mul (mul b c) (a-u) + mul (mul u c) (b-v) + mul (mul u v) (c-t) := by
  rw [map_sub,map_sub,map_sub,mul_flip b c a,mul_comm' b a,mul_flip b c u,
    mul_comm' b u,mul_flip u c b,mul_flip u c v]
  abel

lemma tri_est {A B C E : Spectrum}
    (ha : Growth K A) (hb : Growth K B) (hc : Growth K C)
    (h₁ : Near K D A B) (h₂ : Near K D C E)
    (hx : x ∈ Icc (0:ℝ) 1) (hp : p ∈ triangle) :
    ‖tri A A C x p - tri B B E x p‖ ≤ 2.1^2*D*weight K x*costs p := by
  obtain ⟨hu,hv,ht⟩ := coords hp
  rw [tri,tri,tri_diff,costs,mul_add,mul_add]
  exact norm_add_le_of_le (norm_add_le_of_le
    (slot_est ha hc h₁ hx hu hv ht (by unfold part; ring))
    (slot_est hb hc h₁ hx hv hu ht (by unfold part; ring)))
    (slot_est hb hb h₂ hx ht hu hv (by unfold part; ring))


lemma averaged_est {A B C E : Spectrum}
    (ha : Growth K A) (hb : Growth K B) (hc : Growth K C)
    (h₁ : Near K D A B) (h₂ : Near K D C E)
    (ca : ContinuousOn A (Icc 0 1)) (cb : ContinuousOn B (Icc 0 1))
    (cc : ContinuousOn C (Icc 0 1)) (ce : ContinuousOn E (Icc 0 1))
    (hx : x ∈ Icc (0:ℝ) 1) :
    ‖average3 A A C x - average3 B B E x‖ ≤ 2.94*D*weight K x := by
  rw [average3,average3,← integral_sub (dir_int (tri_cont ca ca cc hx))
    (dir_int (tri_cont cb cb ce hx))]
  apply (norm_integral_le_of_norm_le (costs_int.const_mul (2.1^2*D*weight K x))
    (dir_mem.mono fun p hp => tri_est ha hb hc h₁ h₂ hx hp)).trans_eq
  rw [integral_const_mul,costs_integral]
  ring

end Arc
end DelayedHopf
