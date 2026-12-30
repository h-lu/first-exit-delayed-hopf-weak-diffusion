module

public import HopfSolutions.Proof.SpatialClock
public import HopfSolutions.Proof.ClockExists

/-! Limits of packets along converging phases, also at centers that move with the small parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Geometry

open Packet Theta

structure Cluster (a : Data) (e : ℕ → ℝ) (ξ α t : ℝ) : Prop where
  small : Tendsto e atTop (𝓝[>] 0)
  pos : Tendsto (fun k => Packet.shift a (e k)) atTop (𝓝 ξ)
  phase : Tendsto (fun k => angle a (e k)) atTop (𝓝 α)
  star : Tendsto (fun k => tStar a (e k)) atTop (𝓝 t)

def spatial (a : Data) (η : ℝ) := patch a (series a η) (tStar a η)

variable {a : Data} {e : ℕ → ℝ} {ξ α t : ℝ}

namespace Cluster

variable (h : Cluster a e ξ α t)

include h

lemma wave_lim (ha : a.Valid) {ι : Type*} {l : Filter ι} {k : ι → ℕ} (hk : Tendsto k l atTop)
    {y : ι → ℂ} {z : ℂ} (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun i => series a (e (k i)) (y i)) l (𝓝 (wave a ξ α z)) :=
  converge ha (h.small.comp hk) (h.pos.comp hk) (h.phase.comp hk) hy

lemma power_lim (ha : a.Valid) {ι : Type*} {l : Filter ι} {k : ι → ℕ} (hk : Tendsto k l atTop)
    {y : ι → ℂ} {z : ℂ} (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun i => power (series a (e (k i))) (y i)) l (𝓝 (power (wave a ξ α) z)) := by
  have hu := continuous_star.continuousAt.tendsto.comp hy
  exact (h.wave_lim ha hk hy).mul (continuous_star.continuousAt.tendsto.comp (h.wave_lim ha hk hu))

lemma joint (ha : a.Valid) {z : ℂ} (hz : regular a (wave a ξ α) z) :
    (∀ᶠ u : ℕ × ℂ in atTop ×ˢ 𝓝 z, regular a (series a (e u.1)) u.2) ∧
    Tendsto (fun u : ℕ × ℂ => spatial a (e u.1) u.2) (atTop ×ˢ 𝓝 z)
      (𝓝 (patch a (wave a ξ α) t z)) := by
  have hk : Tendsto (Prod.fst : ℕ × ℂ → ℕ) (atTop ×ˢ 𝓝 z) atTop := tendsto_fst
  have hy : Tendsto (Prod.snd : ℕ × ℂ → ℂ) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  have ht := hz.limit (h.power_lim ha hk hy) (h.power_lim ha hk hy.neg)
  exact ⟨ht.1,(h.star.comp hk).ofReal.neg.add ht.2⟩

lemma height_lim (ha : a.Valid) {x : ℝ} {y : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun k => Clock.S a (e k) (y k)) atTop (𝓝 (height (wave a ξ α) x)) := by
  let F := fun u : ℂ × ℂ => Clock.speed (‖u.1‖^2) (‖u.2‖^2)
  have hc : Continuous F := Clock.continuous_speed (continuous_fst.norm.pow 2)
    (continuous_snd.norm.pow 2) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  have ht := (h.wave_lim ha (k := id) tendsto_id hy.ofReal).prodMk_nhds
    (h.wave_lim ha (k := id) tendsto_id hy.ofReal.neg)
  apply (hc.continuousAt.tendsto.comp ht).congr'
  filter_upwards [h.small.eventually eta_small] with k hk
  rw [Clock.S,norm_plus ha hk.1,norm_minus ha hk.1]
  rfl

lemma limit_max (ha : a.Valid) {x : ℝ} {y r : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 x))
    (hr : Tendsto r atTop (𝓝 0)) (hs : ∀ k, (y k:Space) ∈ sublevel a (e k) (r k)) :
    0 < height (wave a ξ α) x ∧ ∀ w, height (wave a ξ α) w ≤ height (wave a ξ α) x := by
  let S := fun t => 2*a.M / Real.exp (t*(2*a.M))
  have hc : Continuous S := continuous_const.div (by fun_prop) (fun _ => (Real.exp_pos _).ne')
  have ht : S t ≤ height (wave a ξ α) x := by
    have hu := h.star.add hr
    rw [add_zero] at hu
    exact le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp hu) (h.height_lim ha hy)
      (Eventually.of_forall fun k => (Clock.arrival_le ha _ _ _).mp (hs k))
  have hp : 0 < S t := div_pos (mul_pos zero_lt_two ha.M_pos) (Real.exp_pos _)
  refine ⟨hp.trans_le ht,fun w => le_trans ?_ ht⟩
  obtain ⟨_,_,hh⟩ := Clock.clockExists ha
  apply le_of_tendsto_of_tendsto (h.height_lim ha (tendsto_const_nhds (x := w)))
    (hc.continuousAt.tendsto.comp h.star)
  filter_upwards [h.small.eventually hh] with k hk
  change Clock.S a (e k) w ≤ S (tStar a (e k))
  rcases (Clock.S_nonneg a (e k) w).eq_or_lt with he|he
  · rw [← he]
    exact (div_pos (mul_pos zero_lt_two ha.M_pos) (Real.exp_pos _)).le
  have hle := hk.2.1.2 ⟨w,Clock.arrival_eq he⟩
  have he' : S (Clock.value a (Clock.S a (e k) w)) = Clock.S a (e k) w := by
    have hm := mul_pos zero_lt_two ha.M_pos
    unfold S
    rw [Clock.value,div_mul_cancel₀ _ hm.ne',Real.exp_log (div_pos hm he),
      div_div_cancel₀ hm.ne']
  exact he'.symm.le.trans (div_le_div_of_nonneg_left (mul_pos zero_lt_two ha.M_pos).le
    (Real.exp_pos _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle
      (mul_pos zero_lt_two ha.M_pos).le)))

end Cluster

end Geometry
end DelayedHopf
