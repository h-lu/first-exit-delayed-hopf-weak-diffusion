module

public import HopfSolutions.Proof.Packet

/-! The central scaling and the residual quadratic phase for each fixed integer offset. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Packet

open Complex (I)

variable {a : Data}

def shift (a : Data) (η : ℝ) := k₀ a η - a.H^2 / (8*Real.sqrt a.D) - N a η

lemma bounded (a : Data) :
    ∃ S : Set (ℝ × ℝ), IsCompact S ∧ ∀ η, (shift a η,angle a η) ∈ S := by
  let h := a.H^2/(8*Real.sqrt a.D)
  refine ⟨Icc (-1-h) (1-h) ×ˢ Icc 0 (2*π),isCompact_Icc.prod isCompact_Icc,?_⟩
  intro η
  have ht : |(N a η:ℝ) - k₀ a η| ≤ 1 := odd_distance _
  have hb := abs_le.mp ht
  refine ⟨?_,?_,?_⟩
  · unfold shift h
    constructor <;> linarith
  · exact mul_nonneg (by positivity) (Int.fract_nonneg _)
  · exact mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le

lemma off_mem (ha : a.Valid) (m : ℤ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), m ∈ offsets a η := by
  have ht := ((eta_tendsto.pow 2).const_mul (Real.sqrt a.D)).mul_const (2 * |(m:ℝ)|)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] at ht
  filter_upwards [Band.N_bound ha,eta_small,ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)]
    with η hn he h
  rw [Band.mem_offsets]
  have hd := mul_pos (Real.sqrt_pos.mpr ha.D_pos) (pow_pos he.1 2)
  exact_mod_cast lt_of_mul_lt_mul_left (h.trans_le hn.1) hd.le

lemma scale_N (ha : a.Valid) :
    Tendsto (fun η => η^2 * (N a η:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 ((Real.sqrt a.D)⁻¹)) := by
  have hs : Tendsto (fun η => η^2 * ((N a η:ℝ) - k₀ a η)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun η => ?_)
      (show Tendsto (fun η => η^2) (𝓝[>] (0:ℝ)) (𝓝 0) by simpa using eta_tendsto.pow 2)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg η)]
    exact mul_le_of_le_one_right (sq_nonneg _) (odd_distance _)
  have h := hs.add ((Band.k_lim a).div_const (Real.sqrt a.D))
  rw [zero_add,one_div] at h
  apply h.congr'
  filter_upwards [eta_small] with η he
  rw [← Band.center_eq ha he.1]
  have hd := Real.sqrt_pos.mpr ha.D_pos
  field_simp
  ring

lemma omega_zero (ha : a.Valid) :
    Tendsto (fun η => omega a η (N a η)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (((scale_N ha).pow 2).const_mul a.D).const_sub 1
  have he : 1 - a.D * (Real.sqrt a.D)⁻¹ ^ 2 = 0 := by
    rw [inv_pow,Real.sq_sqrt ha.D_pos.le,mul_inv_cancel₀ ha.D_pos.ne',sub_self]
  rw [he] at h
  exact h.congr fun η => by unfold omega eps; ring

lemma slope_zero (ha : a.Valid) :
    Tendsto (slope a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (((tendsto_s₀ a).sub_const a.p).add
    ((omega_zero ha).const_mul (2*a.p))).const_mul a.D
  unfold slope
  simpa using h

variable {ι : Type*} {l : Filter ι} {e : ι → ℝ} {α : ℝ}

lemma phase_limit (ha : a.Valid) (he : Tendsto e l (𝓝[>] 0))
    (hα : Tendsto (fun k => angle a (e k)) l (𝓝 α)) (m : ℤ) :
    Tendsto (fun k => modPhase a (e k) m) l (𝓝 (α*m - 4*a.p*a.D*(m:ℝ)^2)) := by
  have h0 := (eta_tendsto.comp he).pow 2
  have hv := (((scale_N ha).comp he).const_mul 2).mul_const (m:ℝ)
  have h := ((hα.mul_const (m:ℝ)).add (((slope_zero ha).comp he).mul_const ((m:ℝ)^2))).sub
    (((hv.add (h0.mul_const ((m:ℝ)^2))).pow 2).const_mul (a.p * a.D^2))
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at h
  have h' : a.p * a.D^2 * (2 * (Real.sqrt a.D)⁻¹ * m)^2 = 4*a.p*a.D*(m:ℝ)^2 := by
    rw [mul_pow,mul_pow,inv_pow,Real.sq_sqrt ha.D_pos.le]
    have hd := ha.D_pos
    field_simp
    ring
  rw [h'] at h
  exact h

end Packet
end DelayedHopf
