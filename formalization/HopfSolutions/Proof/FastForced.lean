module

public import HopfSolutions.Proof.FastZero

/-! Comparison of the mixed terminal mode with the constant forced polynomial. -/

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
variable {F : System}

variable {f : Channel → ℕ → ℂ}

def equilibrium (a : Data) (η : ℝ) (f : Channel → ℕ → ℂ) (i : Channel) :=
  (-(η:ℂ)^2 / i.coeff a.Λ) • f i

lemma coeff_ne (a : Data) (i) : Channel.coeff i a.Λ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [Scaled.coeff_abs]; exact norm_ne_zero_iff.mpr Data.Valid.Λ_ne)

lemma equilibrium_exact (a η χ z f i d) :
    -symbol a η i 0 * equilibrium a η f i d + (coefficients a η χ z f).feed i 0 d = 0 := by
  rw [symbol_zero,neg_neg,equilibrium,Pi.smul_apply,smul_eq_mul,← mul_assoc,
    mul_div_cancel₀ _ (coeff_ne a i)]
  simp [coefficients]

lemma equilibrium_bound (hf : pnorm m r (f i) ≤ H) (a η) :
    pnorm m r (equilibrium a η f i) ≤ η^2*H/‖a.Λ‖ := by
  rw [equilibrium,pnorm_scale,norm_div,norm_neg,norm_pow,Scaled.coeff_abs,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  exact (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ η^2/‖a.Λ‖)).trans_eq (by ring)

lemma equilibrium_actual (a η X i) :
    equilibrium a η (source a X) i = (η:ℂ)^2 • Scaled.forced a X i := by
  funext d
  cases i <;> simp [equilibrium,source,Scaled.forced,Channel.coeff] <;> ring

def residual (a : Data) (η : ℝ) (f : Channel → ℕ → ℂ) (P : Jet) (i : Channel) :=
  P i 0 - equilibrium a η f i

lemma residual_deriv (hu : (coefficients a η χ z f).Solves m T P U) (i)
    (hd : d ≤ m) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => residual a η f (U s) i d)
      (-symbol a η i 0 * residual a η f (U t) i d +
        extra (coefficients a η χ z f) t (U t) i 0 d) (Icc 0 T) t := by
  have hh := ((hu i 0 d hd).2 t ht).sub_const (equilibrium a η f i d)
  have he := equilibrium_exact a η χ z f i d
  convert hh using 1
  all_goals first | rfl | (simp only [residual,extra,System.load,coefficients,Pi.sub_apply,Pi.add_apply] at *; linear_combination -he)

lemma residual_end (hu : (coefficients a η χ z f).Solves m T P U) (i)
    (hr : 0 ≤ r) (hf : pnorm m r (f i) ≤ H) :
    pnorm m r (residual a η f (U T) i) ≤ η^2*H/‖a.Λ‖ := by
  apply le_trans _ (equilibrium_bound hf a η)
  apply pnorm_le hr
  intro d hd
  have he : U T i 0 d = 0 := by simpa [start,datum] using (hu i 0 d hd).1
  simp [residual,he]


lemma terminal_small (ha : a.Valid) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Real.exp (-a.p*terminal η) ≤ η := by
  have hp := ha.p_pos
  filter_upwards [eta_small,tendsto_L.eventually (eventually_ge_atTop (1/a.p))]
    with η he hl
  have h₁ := (div_le_iff₀ hp).mp hl
  rw [← Real.le_log_iff_exp_le he.1,terminal,← neg_neg (Real.log η),← L_eq]
  linarith only [mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans he.2.2.1)]

def residualCost (a : Data) (χ₀ D A B H : ℝ) :=
  H/‖a.Λ‖ + extraCost a χ₀ D A B / a.p

lemma residual_bound (h : Environment a χ₀ K D η) (hz : ‖z‖ ≤ K)
    (hr : 0 < r) (hm : Mesh η r) (hc : |χ| ≤ χ₀)
    (hs : Real.exp (-a.p*terminal η) ≤ η) (hH : 0 ≤ H)
    (hf : ∀ i, pnorm (smallDegree η) r (f i) ≤ H)
    (hu : Path (Icc 0 (terminal η)) (smallDegree η) r (A*√η) U)
    (he : ∀ t ∈ Icc 0 (terminal η), Budget (smallDegree η) r (η^2*B) (evenPart (U t)))
    (hv : (coefficients a η χ z f).Solves (smallDegree η) (terminal η) P U) (i) :
    pnorm (smallDegree η) r (residual a η f (U 0) i) ≤ residualCost a χ₀ D A B H * η^3 := by
  have hd := extra_cont (h.admissible hz hc hr hm hH hf).cont hr hu
  have hh := backward_error (g := fun t => residual a η f (U t) i)
    (f := fun t => extra (coefficients a η χ z f) t (U t) i 0)
    hr.le (symbol_re_zero a η i) h.valid.p_pos (terminal_nn η) (hd i 0)
    (fun t ht => zero_extra h hz hr hm ht hc (hu.budget _ ht) (he _ ht) f i)
    (fun _ h' _ ht => residual_deriv hv i h' ht)
  exact hh.trans ((add_le_add (mul_le_mul hs (residual_end hv i hr.le (hf i))
    (pnorm_nn hr.le _ _) h.small.1.le) le_rfl).trans_eq (by unfold residualCost; ring))

end Fast
end DelayedHopf
