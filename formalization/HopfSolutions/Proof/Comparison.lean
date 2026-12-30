module

public import HopfSolutions.Proof.PairBounds
public import HopfSolutions.Proof.Early

/-! Comparison of both observables of the linear PDE with the same exact band root equation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band
variable {a : Data} {C : ℝ}


def U (a : Data) (η t : ℝ) := recombine a η (incidentCoeff a η (slow a η t))

lemma A_eq (a : Data) (η t : ℝ) (i : Side) (X : Space) :
    A a η t i X = Complex.exp (-a.lam*t) * incident a η t i X := by
  unfold A pair poly F incident
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

lemma recombine_eq (a : Data) (η t : ℝ) :
    recombine a η (F a η t) = Complex.exp (-a.lam*t) • U a η t := by
  ext1 X
  change join (N a η) (A a η t) X =
    Complex.exp (-a.lam*t) * join (N a η) (incident a η t) X
  rw [join,join,A_eq,A_eq]
  ring

lemma B_eq (a : Data) (j : Observer) (η t : ℝ) :
    B a j η t = Real.exp (-a.M*t) * envelope j (incident a η t) := by
  cases j with
  | rms =>
    unfold B A
    rw [← rms_pair, recombine_eq,obs_scale,norm_exp_lam,U,rms_pair,incident_pair]
  | peak =>
    have h (X : Space) :
        ‖A a η t .plus X‖ + ‖A a η t .minus X‖ = Real.exp (-a.M*t) *
          (‖incident a η t .plus X‖ + ‖incident a η t .minus X‖) := by
      rw [A_eq,A_eq,norm_mul,norm_mul,norm_exp_lam,mul_add]
    obtain ⟨X,hX,hx⟩ := peak_attained (A_cont a η t)
    have hc (i : Side) : Continuous (incident a η t i) := pair_cont _ _ _ _
    obtain ⟨Y,hY,hy⟩ := peak_attained hc
    unfold B
    apply le_antisymm
    · rw [hX,h]; exact mul_le_mul_of_nonneg_left (hy X) (Real.exp_pos _).le
    · rw [hY,← h]; exact hx Y

def prediction (a : Data) (j : Observer) (η t : ℝ) := factor a η t * B a j η t

lemma prediction_eq (ha : a.Valid) {η : ℝ} (he : 0 < η) (j : Observer) (t : ℝ) :
    prediction a j η t = Real.sqrt η * envelope j (incident a η t) := by
  rw [prediction,factor_eq ha he,B_eq,mul_assoc,← mul_assoc (Real.exp _),← Real.exp_add,
    neg_mul,add_neg_cancel,Real.exp_zero,one_mul]

lemma unscale (ha : a.Valid) {η : ℝ} (he : 0 < η) (j : Observer) (t : ℝ) :
    obs j ((Real.sqrt η : ℂ) • U a η t) =
      factor a η t * obs j (recombine a η (F a η t)) := by
  rw [recombine_eq,obs_scale,obs_scale,norm_exp_lam,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),factor_eq ha he,mul_assoc,
    ← mul_assoc (Real.exp _),← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_mul]

lemma recombine_error (ha : a.Valid) (C : ℝ) :
    ∃ K > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j t, t ∈ Icc 0 (linCenter a η + C) →
    |obs j (recombine a η (F a η t)) - B a j η t| ≤ K * η^2 := by
  obtain ⟨P,hP,h⟩ := A_upper ha C
  have := ha.D_pos
  refine ⟨2*P*π*4*Real.sqrt a.D,by positivity,?_⟩
  filter_upwards [h,N_bound ha] with η he hn j t ht
  cases j with
  | rms => rw [rms_pair, B,A, sub_self,abs_zero]; positivity
  | peak =>
    apply (peak_error (u := recombine a η (F a η t)) hn.2.1 (A_cont a η t)
      rfl hP.le (he t ht).2).trans
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hn.2.2 Real.pi_pos.le) (by positivity : 0 ≤ 2*P)).trans
    exact le_of_eq (by ring)

theorem comparison (ha : a.Valid) (C : ℝ) :
    ∃ K > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
    ∀ u, Mild a η 0 u → ∀ j t, t ∈ Icc 0 (linCenter a η + C) →
      |observe j u (slow a η t) - prediction a j η t| ≤ K * η^2 := by
  obtain ⟨P,hP,h⟩ := recombine_error ha C
  obtain ⟨Q,hQ,h'⟩ := field_error ha C
  refine ⟨Q + Real.exp (a.M*C) * P,by positivity,?_⟩
  filter_upwards [h,h',eta_small] with η hp hq he u hu j t ht
  have hd : |obs j (u (slow a η t)) - obs j ((Real.sqrt η : ℂ) • U a η t)| ≤ Q * η^2 := by
    apply obs_close j (by positivity)
    intro X
    rw [ContinuousMap.smul_apply]
    have hx := hq u hu t ht X
    rw [Complex.real_smul] at hx
    exact hx
  rw [observe_eq,add_mul]
  apply (abs_sub_le _ (obs j ((Real.sqrt η : ℂ) • U a η t)) _).trans
  apply add_le_add hd
  rw [unscale ha he.1,prediction,← mul_sub,abs_mul,abs_of_pos (factor_pos _ _ _),mul_assoc]
  exact mul_le_mul (factor_le ha ht.2) (hp j t ht) (abs_nonneg _) (Real.exp_pos _).le

end Band
end DelayedHopf
