module

public import HopfSolutions.Proof.PacketTheta
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Convergence on bounded complex strips with moving spatial argument. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Packet

open Complex (I)

variable {a : Data} {ι : Type*} {l : Filter ι} {e : ι → ℝ} {ξ α : ℝ}

lemma gaussian_osc {r : ℝ} (hr : 0 < r) (z : ℂ) (m : ℤ) :
    Band.G r m * ‖osc m z‖ ≤
      Real.exp (z.im^2 / (2*r)) * Band.G (r/2) m := by
  rw [Band.G,Band.G,osc,Complex.norm_exp,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_im,Complex.I_re,Complex.intCast_re,
    Complex.intCast_im,mul_one,mul_zero,zero_mul,add_zero,zero_sub]
  field_simp
  nlinarith [sq_nonneg (r*m+z.im)]

lemma dominates (ha : a.Valid) (B : ℝ) :
    ∃ g : ℤ → ℝ, Summable g ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ z : ℂ, |z.im| ≤ B →
      ∀ m, ‖active a η m * osc m z‖ ≤ g m := by
  obtain ⟨r,K,hr,hK,h⟩ := damped ha
  refine ⟨fun m => K * (Real.exp (B^2 / (2*r)) * Band.G (r/2) m),
    ((Band.G_sum (half_pos hr)).mul_left _).mul_left _,?_⟩
  filter_upwards [h] with η hη z hz m
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_right (hη m) (norm_nonneg _)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK.le
  apply (gaussian_osc hr z m).trans
  apply mul_le_mul_of_nonneg_right _ (Band.G_pos _ _).le
  rw [Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg _) hz 2)
    (by positivity)

theorem converge (ha : a.Valid) (he : Tendsto e l (𝓝[>] 0))
    (hx : Tendsto (fun k => shift a (e k)) l (𝓝 ξ))
    (hα : Tendsto (fun k => angle a (e k)) l (𝓝 α))
    {z : ι → ℂ} {w : ℂ} (hz : Tendsto z l (𝓝 w)) :
    Tendsto (fun k => series a (e k) (z k)) l (𝓝 (wave a ξ α w)) := by
  let F (k : ι) (m : ℤ) := active a (e k) m * osc m (z k)
  let G (m : ℤ) := mode a ξ α m * osc m w
  have h (m : ℤ) : Tendsto (F · m) l (𝓝 (G m)) :=
    (active_limit ha he hx hα m).mul ((hz.const_mul (m:ℂ)).mul_const I).cexp
  obtain ⟨g,hg,hb⟩ := dominates ha (|w.im| + 1)
  have h1 := (Complex.continuous_im.continuousAt.tendsto.comp hz).abs.eventually_le_const
    (by linarith : |w.im| < |w.im| + 1)
  have h2 : ∀ᶠ k in l, ∀ m, ‖F k m‖ ≤ g m := by
    filter_upwards [he.eventually hb,h1] with k hk hu
    exact hk (z k) hu
  have ht : Tendsto (fun k => ∑' m, F k m) l (𝓝 (∑' m, G m)) :=
    tendsto_tsum_of_dominated_convergence hg h h2
  rw [show ∑' m, G m = wave a ξ α w from (limit_sum ha ξ α w).tsum_eq] at ht
  exact ht.congr fun k => (sum_active a (e k) (z k)).tsum_eq

end Packet
end DelayedHopf
