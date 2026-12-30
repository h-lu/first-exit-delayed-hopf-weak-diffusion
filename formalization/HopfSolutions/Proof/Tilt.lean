module

public import HopfSolutions.Proof.Basic

/-! A clipped one-sided slope for the contour estimates. Horizontal motion suffices for V ≤ 0. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {α γ U V β : ℝ}

lemma q_pos (ha : a.Valid) : 0 < a.q := ha.p_pos.trans ha.p_lt_q
lemma q_margin (ha : a.Valid) : 0 < 1-a.q^2 := by nlinarith [q_pos ha,ha.q_lt_one]
lemma pq_margin (ha : a.Valid) : 0 < 1-a.p*a.q := by
  nlinarith [mul_lt_mul_of_pos_right ha.p_lt_q (q_pos ha),q_margin ha]

/-- The residual detuning stays constant on this straight part of the path. -/
structure Tilt (a : Data) (α γ : ℝ) : Prop where
  lo : 0 ≤ α
  hi : α ≤ a.q
  lower : γ < 0 → α = 0
  upper : 0 < γ → α = a.q

lemma tilt_exists (ha : a.Valid) (U V : ℝ) :
    ∃ α γ, Tilt a α γ ∧ V = α*U + γ := by
  have hq := q_pos ha
  by_cases hv : V ≤ 0
  · exact ⟨0,V,⟨le_rfl,hq.le,fun _ => rfl,fun h => False.elim (not_lt.mpr hv h)⟩,by ring⟩
  by_cases he : a.q*U ≤ V
  · exact ⟨a.q,V-a.q*U,⟨hq.le,le_rfl,fun h => by linarith,fun _ => rfl⟩,by ring⟩
  have hu : 0 < U := pos_of_mul_pos_right (show 0 < a.q*U by linarith) hq.le
  exact ⟨V/U,0,⟨div_nonneg (le_of_not_ge hv) hu.le,(div_le_iff₀ hu).mpr (le_of_not_ge he),
    fun h => (lt_irrefl _ h).elim,fun h => (lt_irrefl _ h).elim⟩,by field_simp; ring⟩

namespace Tilt

lemma residue (h : Tilt a α γ) : 0 ≤ α*γ := by
  rcases lt_or_ge γ 0 with hg | hg
  · simp [h.lower hg]
  · exact mul_nonneg h.lo hg

lemma margin (h : Tilt a α γ) : 1-a.q^2 ≤ 1-α^2 :=
  sub_le_sub_left (pow_le_pow_left₀ h.lo h.hi _) _

lemma normal (h : Tilt a α γ) (ha : a.Valid) : 0 < 1-α^2 :=
  (q_margin ha).trans_le h.margin

lemma speed (h : Tilt a α γ) (ha : a.Valid) (hb : β ≤ α) : 0 < 1-a.p*β :=
  (pq_margin ha).trans_le (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (hb.trans h.hi) ha.p_pos.le) _)

lemma bound (h : Tilt a α γ) (ha : a.Valid) (hb : β ∈ Icc (-α) α) :
    (a.p-β)^2 ≤ 4 := by
  have hh : |a.p-β| ≤ 2 :=
    abs_le.mpr ⟨by linarith [ha.p_pos,h.hi,ha.q_lt_one,hb.2],
      by linarith [ha.p_lt_one,h.hi,ha.q_lt_one,hb.1]⟩
  nlinarith [sq_abs (a.p-β),abs_nonneg (a.p-β)]

end Tilt

def cost (a : Data) := min (a.c*(1-a.q^2)/4)
  (min ((a.q-a.p)^2/4) (min (1/2) (a.p*(1-a.p*a.q)/4)))

lemma cost_pos (ha : a.Valid) : 0 < cost a := by
  have := ha.c_pos
  have := q_margin ha
  have := pq_margin ha
  have := sub_pos.mpr ha.p_lt_q
  have := ha.p_pos
  unfold cost
  positivity

lemma coercive (ha : a.Valid) (h : Tilt a α γ) (hb : β ∈ Icc (-α) α) :
    cost a * (a.p-β)^2 ≤ (a.p-α)^2 + a.p*(α-β)*(1-a.p*α) := by
  have hi : cost a ≤ 1/2 :=
    (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hj : cost a ≤ a.p*(1-a.p*a.q)/4 :=
    (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  have hk : cost a ≤ a.p*(1-a.p*α)/4 := by
    apply hj.trans
    have := ha.p_pos
    gcongr
    exact h.hi
  have h₁ := mul_le_mul_of_nonneg_right hi (sq_nonneg (a.p-α))
  have h₂ := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hb.2)
  have h₃ : (a.p-β)^2 ≤ 2*(a.p-α)^2 + 4*(α-β) := by
    nlinarith [sq_nonneg ((a.p-α)-(α-β)),hb.1,hb.2,h.hi,ha.q_lt_one,
      mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ 2-(α-β) by linarith [hb.1,h.hi,ha.q_lt_one])]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (cost_pos ha).le]

end Contour
end DelayedHopf
