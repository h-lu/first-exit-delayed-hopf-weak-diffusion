module

public import HopfSolutions.Proof.ApexMode

/-! The loss in common gain pays for the source cost and an exponential around the actual odd carrier. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {b e η α γ ω H : ℝ} {z : ℂ}

lemma positive_r (ha : a.Valid) (h : Tilt a α γ) (hv : V ω z = α*U a ω z+γ)
    (hr : 0 ≤ rate α γ (U a ω z)) : 0 ≤ r a z := by
  have hu : 0 ≤ U a ω z :=
    nonneg_of_mul_nonneg_right (h.residue.trans (sub_nonneg.mp hr)) (h.normal ha)
  have he : 0 ≤ U a ω z-α*V ω z := by rw [hv]; unfold rate at hr; linarith
  have hp : 0 ≤ U a ω z-a.p*V ω z := by
    rcases le_total γ 0 with hg|hg
    · have ht := mul_nonneg (h.speed ha le_rfl).le hu
      rw [hv]
      linarith only [ht,mul_nonpos_of_nonneg_of_nonpos ha.p_pos.le hg]
    · rcases hg.eq_or_lt with ht|ht
      · rw [hv,← ht]
        linarith only [mul_nonneg (h.speed ha le_rfl).le hu]
      · have hi : 0 ≤ V ω z := hv.symm ▸ add_nonneg (mul_nonneg h.lo hu) hg
        rw [h.upper ht] at he
        linarith only [he,mul_le_mul_of_nonneg_right ha.p_lt_q.le hi]
  unfold U V at hp
  unfold r
  linarith only [hp,mul_le_mul_of_nonneg_left (le_abs_self z.im) ha.p_pos.le]

def price (a : Data) := 8*a.σ/(a.c*Real.sqrt a.D)
lemma price_pos (ha : a.Valid) : 0 < price a := by
  have := ha.c_pos; have := ha.D_pos; have := ha.σ_pos
  unfold price
  positivity

lemma frequency_distance (ha : a.Valid) (he : 0 < η)
    (hn : 1/4 ≤ Real.sqrt a.D*η^2*(N a η:ℝ)) (hN : 0 < N a η) (j : ℤ) :
    2*a.σ*|Initial.gap a η j| ≤ price a*
      |a.c*omega a η j - a.c*omega a η (N a η)| /η^2 := by
  have hd := Real.sqrt_pos.mpr ha.D_pos
  have hc := ha.c_pos
  have hs := ha.σ_pos
  have hn' : 0 < (N a η:ℝ) := by exact_mod_cast hN
  have heq : a.c*omega a η j - a.c*omega a η (N a η) =
      -(a.c*Real.sqrt a.D*η^2)*(Real.sqrt a.D*η^2*(|(j:ℝ)|+(N a η:ℝ)))*Initial.gap a η j := by
    unfold omega eps Initial.gap
    rw [show -(a.c*Real.sqrt a.D*η^2)*(Real.sqrt a.D*η^2*(|(j:ℝ)|+(N a η:ℝ))) =
      -(a.c*η^4*Real.sqrt a.D^2)*(|(j:ℝ)|+(N a η:ℝ)) by ring, Real.sq_sqrt ha.D_pos.le]
    linear_combination a.c*a.D*η^4*(sq_abs (j:ℝ))
  have hx : 1/4 ≤ Real.sqrt a.D*η^2*(|(j:ℝ)|+(N a η:ℝ)) :=
    hn.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (by positivity))
  rw [heq,abs_mul,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < a.c*Real.sqrt a.D*η^2),
    abs_of_pos (by positivity : 0 < Real.sqrt a.D*η^2*(|(j:ℝ)|+(N a η:ℝ))),price]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hx (abs_nonneg (Initial.gap a η j))]

lemma detune_triangle {x y u v : ℝ} :
    |x-y| ≤ |x-u| + |u-v| + |y-v| := by
  apply (abs_sub_le x v y).trans
  rw [abs_sub_comm v y]
  exact add_le_add (abs_sub_le x u v) le_rfl

lemma source_price (ha : a.Valid) (he : 0 < η) (hb : Opening a η b)
    (hz : z ∈ wedge a b e) (hn : 1/4 ≤ Real.sqrt a.D*η^2*(N a η:ℝ)) (hN : 0 < N a η)
    (hh : |a.c*omega a η (N a η)-nu a b| ≤ H*η^2)
    (j : ℤ) (h : Tilt a α γ) (hv : V (omega a η j) z = α*U a (omega a η j) z+γ)
    (hr : 0 ≤ rate α γ (U a (omega a η j) z)) :
    -a.σ*|(j:ℝ)| + peak a (omega a η j) z α γ/eps η ≤
      (-a.σ*(N a η:ℝ)+φ a b/eps η) + exponent a η b (price a) z -
      a.σ*|Initial.gap a η j| + (price a * H + price a^2/(4*loss a)) := by
  let x := a.c*omega a η j - nu a z
  have ht : |a.c*omega a η j - a.c*omega a η (N a η)| ≤
      |x| + deltaNu a η b z + H*η^2 := by
    rw [deltaNu,min_eq_left (hb.shift ha hz (positive_r ha h hv hr))]
    exact detune_triangle.trans (add_le_add le_rfl hh)
  have hp := price_pos ha
  have hi := (frequency_distance ha he hn hN j).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hp.le) (sq_nonneg _))
  rw [mul_add, mul_add,add_div,add_div,← mul_assoc _ H, mul_div_cancel_right₀ _ (by positivity)] at hi
  have h₁ := cost_scaled (x := x) (loss_pos ha) he (price a)
  have h₂ := div_le_div_of_nonneg_right (gain_loss ha h hv hr) (eps_pos he).le
  have h₃ : -a.σ*|(j:ℝ)| ≤ -a.σ*(N a η:ℝ)+a.σ*|Initial.gap a η j| := by
    have hs := mul_le_mul_of_nonneg_left (neg_le_abs (Initial.gap a η j)) ha.σ_pos.le
    unfold Initial.gap at *
    linarith only [hs]
  rw [exponent,sub_div]
  rw [add_div] at h₂
  unfold x at *
  linarith only [hi,h₁,h₂,h₃]

end Contour
end DelayedHopf
