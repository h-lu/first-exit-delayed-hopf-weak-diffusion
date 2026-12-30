module

public import HopfSolutions.Proof.Damping

/-! Gaussian error estimates uniform in time and frequency, including a nonvanishing central mode. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Band
variable {a : Data} {C : ℝ}


open Asymptotics

lemma Near.damped {X : Type*} {l : Filter X} {μ e f p : X → ℝ} {r : ℝ}
    (h : Near l μ e f p) (hr : 0 < r) :
    ∃ K > (0 : ℝ), ∀ᶠ x in l, |f x - p x| * weight μ (-r) x ≤
      K * |e x| * weight μ (-(r/2)) x := by
  obtain ⟨K,hK,hk⟩ := isBigO_iff'.mp (h.error _ (half_pos hr))
  refine ⟨K,hK,?_⟩
  filter_upwards [hk] with x hx
  rw [Real.norm_eq_abs, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (weight_pos _ _ _).le] at hx
  apply (mul_le_mul_of_nonneg_right hx (weight_pos μ (-r) x).le).trans
  rw [← mul_assoc, mul_assoc (K * |e x|), weight_mul, show r / 2 + -r = -(r/2) by ring]

def P (a : Data) (x : Site) := 2 * π * a.μ ^ 2 * R x ^ 8
def P₀ (a : Data) := 2 * π * a.μ ^ 2 * (Real.sqrt a.D) ^ 8

lemma P₀_pos (ha : a.Valid) : 0 < P₀ a := by
  have := ha.μ_pos
  have := ha.D_pos
  unfold P₀
  positivity

lemma P_near (ha : a.Valid) (C : ℝ) :
    Near (run a C) (m a) δ (P a) (fun _ => P₀ a) :=
  (Near.const (2 * π * a.μ ^ 2)).mul ((R_near ha C).pow 8)

lemma F_asymptotic (ha : a.Valid) (C : ℝ) :
    ∃ K > (0 : ℝ), ∀ᶠ x in run a C,
      |‖F a x.η x.t x.j‖ ^ 2 - gaussian a x.η x.j| ≤
        K * δ x * weight (m a) (-(rate a/2)) x := by
  obtain ⟨Z,hZ,hz⟩ := exp_bounds ha C
  obtain ⟨U,hU,hu⟩ := (P_near ha C).damped (rate_pos ha)
  obtain ⟨V,hV,hv⟩ := (E_near ha C).damped (rate_pos ha)
  have hp := P₀_pos ha
  refine ⟨Z * (U + P₀ a * V), by positivity,?_⟩
  filter_upwards [hz,hu,hv,(at_scale a C).eventually (k_small ha), in_range a C,δ_small a C]
    with x hx h₁ h₂ hk hj he
  rw [F_sq ha he.1 hj.2 hk.2.2.1 hk.2.2.2.1, gaussian_eq ha]
  change |P a x * Real.exp (E a x) - P₀ a * Real.exp (E₀ a x)| ≤ _
  have hd : 0 < δ x := he.1.trans_le he.2.1
  rw [abs_of_pos hd] at h₁ h₂
  rw [show P a x * Real.exp (E a x) - P₀ a * Real.exp (E₀ a x) =
    (P a x - P₀ a) * Real.exp (E a x) +
      P₀ a * (Real.exp (E a x) - Real.exp (E₀ a x)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos hp]
  apply (add_le_add (mul_le_mul_of_nonneg_left hx.1 (abs_nonneg (P a x - P₀ a)))
    (mul_le_mul_of_nonneg_left hx.2 hp.le)).trans
  linarith only [mul_le_mul_of_nonneg_left h₁ hZ.le,
    mul_le_mul_of_nonneg_left h₂ (mul_pos hZ hp).le]

lemma F_upper (ha : a.Valid) (C : ℝ) :
    ∃ K > (0 : ℝ), ∀ᶠ x in run a C,
      ‖F a x.η x.t x.j‖ ≤ K * weight (m a) (-(rate a/4)) x := by
  obtain ⟨Z,hZ,hz⟩ := exp_bounds ha C
  obtain ⟨U,hU,hu⟩ := (P_near ha C).now.damped (rate_pos ha)
  refine ⟨Real.sqrt (Z * U),by positivity,?_⟩
  filter_upwards [hz,hu,(at_scale a C).eventually (k_small ha), in_range a C,δ_small a C]
    with x hx h₁ hk hj he
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (weight_pos _ _ _).le)
  rw [F_sq ha he.1 hj.2 hk.2.2.1 hk.2.2.2.1, mul_pow,Real.sq_sqrt (by positivity),
    sq (weight _ _ _),weight_mul,show -(rate a/4) + -(rate a/4) = -(rate a/2) by ring]
  change P a x * Real.exp (E a x) ≤ _
  apply (mul_le_mul (le_abs_self _) hx.1 (Real.exp_pos _).le (abs_nonneg (P a x))).trans
  linarith only [mul_le_mul_of_nonneg_left h₁ hZ.le]

lemma gaussian_lower (ha : a.Valid) :
    ∃ k > (0 : ℝ), ∀ η : ℝ, k ≤ gaussian a η (N a η) := by
  let d := a.H ^ 2 / (8 * Real.sqrt a.D)
  let B := a.H ^ 4 * (1 + a.p ^ 2) / (16 * a.c)
  have hp := ha.μ_pos
  have hD := ha.D_pos
  have hc := ha.c_pos
  refine ⟨2 * π * a.μ ^ 2 * a.D ^ 4 * Real.exp (B - 4 * a.D * a.c * (1 + |d|)^2),
    by positivity,fun η => ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sq_abs ((N a η : ℝ) - _)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [← sub_add]
  exact (abs_add_le _ _).trans (add_le_add_left (odd_distance _) _)

lemma F_lower (ha : a.Valid) (C : ℝ) :
    ∃ k > (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 (linCenter a η + C),
      k ≤ ‖F a η t (N a η)‖ := by
  obtain ⟨K,hK,hk⟩ := F_asymptotic ha C
  obtain ⟨B,hB,hb⟩ := gaussian_lower ha
  refine ⟨Real.sqrt (B / 2),by positivity,?_⟩
  filter_upwards [uniform.mp hk,N_bound ha,(tendsto_eta_L.const_mul K).eventually
      (ge_mem_nhds (show K * 0 < B/2 by linarith))] with η hη hn he t ht
  have h := hη t ht _ hn.2.1.le
  simp only [weight,m,δ,sub_self, zero_pow (by decide : 2 ≠ 0),mul_zero,Real.exp_zero,mul_one] at h
  apply Real.sqrt_le_iff.mpr
  exact ⟨norm_nonneg _,by linarith [(abs_le.mp h).1,hb η]⟩

end Band
end DelayedHopf
