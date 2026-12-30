module

public import HopfSolutions.Proof.LowRate

/-! The moving apex of the entrance sector and its uniform positive-rate region. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {b e η : ℝ} {z : ℂ}

structure Opening (a : Data) (η b : ℝ) : Prop extends Apex a b where
  lower : a.B/2*η ≤ b-a.p
  upper : b-a.p ≤ 2*a.B*η
  small : b-a.p ≤ lowRate a

lemma slow_gap (ha : a.Valid) (B : ℝ) :
    ∃ K > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), |slow a η B-a.p-a.B*η| ≤ K*η^2 := by
  obtain ⟨K,hK,h⟩ := Initial.slow_residual ha
  refine ⟨K+|B|,by positivity,?_⟩
  filter_upwards [h,eta_small] with η hη he
  rw [show slow a η B-a.p-a.B*η = (s₀ a η-a.p-a.B*η) + η^3*B by unfold slow; ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (pow_pos he.1 3).le]
  have hv : η^3 ≤ η^2 := pow_le_pow_of_le_one he.1.le he.2.1 (by decide)
  linarith only [hη,mul_le_mul_of_nonneg_right hv (abs_nonneg B)]

lemma opening (ha : a.Valid) (B : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Opening a η (slow a η B) := by
  obtain ⟨K,hK,h⟩ := slow_gap ha B
  have hu : Tendsto (fun η => K*η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using eta_tendsto.const_mul K
  have hv : Tendsto (fun η => 2*a.B*η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using eta_tendsto.const_mul (2*a.B)
  filter_upwards [h,eta_small,apex ha B,hu.eventually (ge_mem_nhds (half_pos ha.B_pos)),
    hv.eventually (ge_mem_nhds (lowRate_pos ha))] with η hd he hb hh hm
  obtain ⟨h₁,h₂⟩ := abs_le.mp hd
  have ht := mul_le_mul_of_nonneg_right hh he.1.le
  have hs := mul_pos ha.B_pos he.1
  exact ⟨hb,by linarith,by linarith,by linarith⟩

lemma Opening.above (h : Opening a η b) (ha : a.Valid) (he : 0 < η) :
    0 < b-a.p := (mul_pos (half_pos ha.B_pos) he).trans_le h.lower

lemma Opening.radius (h : Opening a η b) (ha : a.Valid) (he : 0 < η) (hz : z ∈ wedge a b e) :
    max (r a z) 0 ≤ b-a.p := by
  have hd := mul_nonneg (pq_margin ha).le
    (sub_nonneg.mpr (wedge_time ha h.toApex hz).2)
  exact max_le (by linarith [roof ha hz]) (h.above ha he).le

lemma Opening.phase (h : Opening a η b) (ha : a.Valid) (he : 0 < η) (hz : z ∈ wedge a b e) :
    φ a z ≤ (2*a.B*η)^2/(2*a.c) := by
  have := ha.c_pos
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ 0)
    ((h.radius ha he hz).trans h.upper) 2) (by positivity)

def span (a : Data) := 4*a.B/(1-a.p*a.q)
lemma span_pos (ha : a.Valid) : 0 < span a :=
  div_pos (by have := ha.B_pos; positivity) (pq_margin ha)

lemma Opening.shift (h : Opening a η b) (ha : a.Valid) (hz : z ∈ wedge a b e)
    (hr : 0 ≤ r a z) : |nu a z - nu a b| ≤ span a*η := by
  refine (nu_roof ha h.toApex hz).trans ?_
  rw [span,div_mul_eq_mul_div,le_div_iff₀ (pq_margin ha)]
  linarith only [roof ha hz,hr,h.upper]

lemma phi_base (ha : a.Valid) (h : Opening a η b) (he : 0 < η) :
    φ a b = (b-a.p)^2/(2*a.c) := by
  simp [φ,r,max_eq_left (h.above ha he).le]

end Contour
end DelayedHopf
