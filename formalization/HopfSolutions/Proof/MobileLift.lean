module

public import HopfSolutions.Proof.FactorBounds
public import Mathlib.Analysis.Complex.TaylorSeries

/-! A canonical analytic continuation of bounded real data, compatible with the displacement Taylor coefficients. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Mobile

open Taylor Metric

variable {a : Data} {b : Setup} {η χ χ₀ B K M A C H s t₀ r R x y ε δ κ ρ : ℝ}
variable {z w c t : ℂ} {φ ψ : ℂ → ℂ} {f g : ℝ → ℂ} {u v : ℂ → ℝ → ℂ}
variable {S : Set ℂ} {m n d : ℕ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {L : Waves} {W : Space → Factors} {V : Quad} {F : Frame}

def ext (f : ℝ → ℂ) (z : ℂ) : ℂ := ∑' n : ℕ, coef f n * z^n

lemma ext_eq (hφ : AnalyticOnNhd ℂ φ (ball (0:ℂ) R))
    (he : ∀ᶠ y : ℝ in 𝓝 0, φ y = f y) (hz : ‖z‖ < R) : ext f z = φ z := by
  have hr := (norm_nonneg z).trans_lt hz
  have h₀ : AnalyticAt ℂ φ (↑(0:ℝ)) := by simpa using hφ _ (mem_ball_self hr)
  have hm : z ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr hz
  refine Eq.trans (tsum_congr ?_) (Complex.taylorSeries_eq_on_ball' hm hφ.differentiableOn)
  intro n
  simp only [coef,(iter_restrict h₀ (he.mono fun _ h => h.symm) n).self_of_nhds,Complex.ofReal_zero,sub_zero,
    div_eq_inv_mul]

lemma ext_data (h : Disk R K f) (hz : ‖z‖ < R) :
    AnalyticAt ℂ (ext f) z ∧ ‖ext f z‖ ≤ K := by
  obtain ⟨φ,hφ,he⟩ := h
  have ha : AnalyticOnNhd ℂ φ (ball (0:ℂ) R) :=
    fun _ hw => (hφ _ (mem_ball_zero_iff.mp hw).le).1
  have hr := (norm_nonneg z).trans_lt hz
  have hu : φ =ᶠ[𝓝 z] ext f := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with w hw
    exact (ext_eq ha (agree (by simpa : |(0:ℝ)| < R) he).symm hw).symm
  exact ⟨(hφ _ hz.le).1.congr hu,hu.eq_of_nhds ▸ (hφ z hz.le).2⟩

lemma ext_real (h : Disk R K f) (hx : |x| < R) : ext f x = f x := by
  obtain ⟨φ,hφ,he⟩ := h
  have ha : AnalyticOnNhd ℂ φ (ball (0:ℂ) R) :=
    fun _ hw => (hφ _ (mem_ball_zero_iff.mp hw).le).1
  have hr := (abs_nonneg _).trans_lt hx
  exact (ext_eq ha (agree (by simpa : |(0:ℝ)| < R) he).symm
    (by simpa using hx : ‖(x:ℂ)‖ < R)).trans (he _ hx.le)

lemma ext_germ (h : Disk R K f) (hr : 0 < R) :
    ∀ᶠ y : ℝ in 𝓝 0, ext f y = f y := by
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with y hy
  exact ext_real h (by simpa using hy)

lemma ext_an (h : Disk R K f) : AnalyticOnNhd ℂ (ext f) (ball (0:ℂ) R) :=
  fun _ hz => (ext_data h (mem_ball_zero_iff.mp hz)).1


lemma ext_unique (hφ : AnalyticOnNhd ℂ φ (ball (0:ℂ) R))
    (he : ∀ᶠ y : ℝ in 𝓝 0, φ y = f y) (hz : ‖z‖ < R) : φ z = ext f z :=
  (ext_eq hφ he hz).symm

lemma on_disk (hφ : AnalyticOnNhd ℂ φ (ball (0:ℂ) R))
    (hψ : AnalyticOnNhd ℂ ψ (ball (0:ℂ) R)) (he : ∀ᶠ y : ℝ in 𝓝 0, φ y = ψ y)
    (hz : ‖z‖ < R) : φ z = ψ z := by
  have hr := (norm_nonneg z).trans_lt hz
  exact Theta.real_germ hφ hψ (convex_ball _ _).isPreconnected
    (by simpa using mem_ball_self (x := (0:ℂ)) hr : (↑(0:ℝ):ℂ) ∈ _) he
    (mem_ball_zero_iff.mpr hz)

lemma analytic_disk (hφ : AnalyticOnNhd ℂ φ (ball (0:ℂ) R))
    (hb : ∀ z : ℂ, ‖z‖ < R → ‖φ z‖ ≤ K)
    (he : ∀ x : ℝ, |x| < R → φ x = f x) (hr : r < R) : Disk r K f :=
  ⟨φ,fun _ hz => ⟨hφ _ (mem_ball_zero_iff.mpr (hz.trans_lt hr)),hb _ (hz.trans_lt hr)⟩,
    fun x hx => he x (hx.trans_lt hr)⟩

lemma ext_major (h : Disk R K f) (hz : ‖z‖ ≤ r) (hR : 0 < R) (n : ℕ) :
    ‖coef f n * z^n‖ ≤ K * (r/R)^n := by
  rw [norm_mul,norm_pow,div_pow,← mul_div_assoc,← div_mul_eq_mul_div]
  exact mul_le_mul (h.bound hR n)
    (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity)
    (div_nonneg (h.nn hR) (pow_pos hR _).le)

lemma major_sum (hr : 0 ≤ r) (hR : r < R) (K : ℝ) :
    Summable (fun n : ℕ => K * (r/R)^n) :=
  (summable_geometric_of_lt_one (div_nonneg hr (hr.trans hR.le))
    ((div_lt_one (hr.trans_lt hR)).mpr hR)).mul_left _

lemma ext_sum (h : Disk R K f) (hz : ‖z‖ < R) :
    Summable (fun n : ℕ => coef f n * z^n) :=
  (major_sum (norm_nonneg _) hz K).of_norm_bounded
    (ext_major h le_rfl ((norm_nonneg _).trans_lt hz))

end Mobile
end DelayedHopf
