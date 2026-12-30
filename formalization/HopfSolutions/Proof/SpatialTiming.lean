module

public import HopfSolutions.Proof.SpatialQuiet

/-! Returning to the nominal singularity time with uniform control of the slow-time limit. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spatial

open Peak
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {j n : ℤ} {d m : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : Space → ℝ} {S : Set Space}

lemma offset (a : Data) (χ₀ : ℝ) :
    ∃ M > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ →
      |sc a η χ-sa a η| ≤ M*eps η*L η := by
  obtain ⟨B,hB,hb⟩ := Passage.shift_bound a χ₀
  refine ⟨|8/(3*a.p)|+B,by positivity,?_⟩
  filter_upwards [eta_small] with η he χ hc
  have hx := eps_pos he.1
  have hz := zero_le_one.trans he.2.2.1
  rw [sc,add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos hx,abs_of_nonneg hz,mul_comm _ (eps η)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((abs_sub ..).trans (add_le_add le_rfl (hb _ hc))) hx.le) hz

lemma log_scale (K : ℝ) (hr : 0 < r) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), K*eps η*L η ≤ η^3*r := by
  filter_upwards [eta_small,(cut_zero K).eventually_le_const hr] with η he hh
  rw [show K*eps η*L η = η^3*cut K η by unfold eps cut; ring]
  exact mul_le_mul_of_nonneg_left hh (pow_pos he.1 3).le

lemma near_limit (hl : ClockExists a) (K : ℝ) (hd : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ s : ℝ, |s-sa a η| ≤ η^3*K → |s-a.p| < δ := by
  obtain ⟨M,_,h⟩ := hl
  filter_upwards [h,eta_small,
    (slow_fixed a (-M+a.Y/a.p-K)).eventually_const_lt (sub_lt_self a.p hd),
    (slow_fixed a (M+a.Y/a.p+K)).eventually_lt_const (lt_add_of_pos_right a.p hd)] with
      η hm he h₀ h₁' t ht
  have hp := (pow_pos he.1 3).le
  obtain ⟨h₁'',h₂⟩ := abs_le.mp hm.2.2.1
  rw [sa,slow] at ht
  unfold slow at h₀ h₁'
  exact abs_lt.mpr ⟨by linarith only [h₀,(abs_le.mp ht).1,mul_le_mul_of_nonneg_left h₁'' hp],
    by linarith only [h₁',(abs_le.mp ht).2,mul_le_mul_of_nonneg_left h₂ hp]⟩

lemma shift_price (ha : a.Valid) (hz : z ∈ Ioc 0 a.p) :
    ∃ C > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), |shift a η z| ≤ C*L η := by
  have hp := ha.p_pos
  refine ⟨|lower a z|+|upper a z|+1/(2*a.p),by positivity,?_⟩
  filter_upwards [eta_small,(Logistic.plateau_tendsto a).eventually_le_const
    (ha.p_lt_one.trans_le one_le_two)] with η he h₀
  have hh := shift_bounds ha he.1 h₀ hz
  have ht := le_mul_of_one_le_right (add_nonneg (abs_nonneg (lower a z)) (abs_nonneg (upper a z)))
    he.2.2.1
  have hl := zero_lt_one.trans_le he.2.2.1
  rw [add_mul,div_mul_eq_mul_div,one_mul]
  apply abs_le.mpr
  constructor <;> linarith only [hh.1,hh.2,ht,neg_le_abs (lower a z),le_abs_self (upper a z),
    abs_nonneg (lower a z),abs_nonneg (upper a z),show 0 < L η/(2*a.p) by positivity]

end Spatial
end DelayedHopf
