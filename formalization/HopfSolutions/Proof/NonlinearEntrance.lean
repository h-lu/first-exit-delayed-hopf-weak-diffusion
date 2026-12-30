module

public import HopfSolutions.Proof.SectionNeighborhood
public import HopfSolutions.Proof.BoundedPair

/-! Proposition 2.2 on the full nonlinear solution, with a phase range fixed before all section parameters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late

open Initial (EntranceAt EntranceLaw)
open Contour Cells
variable {a : Data} {B Y h₀ : ℝ}

theorem nonlinear_entrance (ha : a.Valid) (hB : 0 < B) (hY : 0 ≤ Y) (hh : 0 < h₀) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ : ℝ, |χ| ≤ 1 →
      BoundedPair a η χ ∧ ∀ v, Mild a η (-beta χ) v → ∀ A, CarrierPair a η χ A →
        ∀ x : ℝ, |x| ≤ B → x ≤ tStar a η-h₀ → EntranceAt a η v A x Y r K := by
  let H := apexTime a B Y
  let P := B+Y+2*1
  let h := h₀/4
  let w := min 1 h
  have hH : 0 < H := (show 0 < B+1 by positivity).trans_le (apexTime_lower ha B hY)
  have hP : 0 < P := by unfold P; positivity
  have hw : 0 < w := lt_min zero_lt_one (by unfold h; positivity)
  have hw₁ : w ≤ 1 := min_le_left ..
  obtain ⟨p,hp⟩ := frames ha hH (show 0 < h by unfold h; positivity)
  obtain ⟨s,M,hs,hM,hm⟩ := Initial.packet_estimate ha hP
  let r := min s (p.r/32)
  have hr : 0 < r := lt_min hs (by have := p.hr; positivity)
  let V := 3*M*Initial.mass s*(1+Initial.firstMass s)
  have hk := p.uniform_pos a H
  have hg := alg_pos
  refine ⟨r/2,max (p.uniform a H*alg) (V+p.fee a H r),half_pos hr,
    lt_max_of_lt_left (mul_pos hk hg),?_⟩
  filter_upwards [hp,hm,eta_small,Initial.window_real (B := P) ha,Initial.exp_N ha hs 3,
    eventually_strong ha (show 0 < p.r/64 by have := p.hr; positivity),
    left_bound ha B] with η hf hm he hv hd hs' hc χ hχ
  refine ⟨Carrier.boundedPair ha η χ,fun v hu A hA x hx hx' => ?_⟩
  have h₁ : cut a η ≤ x+w := by linarith [(abs_le.mp hx).1]
  have h₂ : x+w < tStar a η-h := by
    have : w ≤ h := min_le_right ..
    unfold h at *
    linarith
  have h₃ : x+w ≤ H := (by linarith [(abs_le.mp hx).2] : x+w ≤ B+1).trans (apexTime_lower ha B hY)
  obtain ⟨u,q⟩ := (hf χ hχ _ h₁ h₂ h₃).solve
  have h₄ : |x+w| ≤ P := by
    apply (abs_add_le ..).trans
    rw [abs_of_pos hw]
    unfold P
    linarith
  have h₅ := hv (x+w) (h₄.trans (le_mul_of_one_le_right hP.le he.2.2.1))
  refine q.at_section hs' hw hY (neighborhood ha hc hx hw₁) h₅ ⟨hr,min_le_right ..⟩
    (fun z hz => ?_) hu hA
  have hz' : ‖z‖ ≤ P := (Initial.strip_subset hx hz).trans (by unfold P; linarith)
  exact ((hm z hz').section_norm hs hM q.carriers.small hd).mono q.he
    (div_le_div_of_nonneg_right (min_le_left ..) zero_le_two) le_rfl

theorem entranceLaw (ha : a.Valid) : EntranceLaw a 1 := by
  intro B hB Y hY h₀ hh
  obtain ⟨r,U,hr,hU,hl⟩ := Initial.linear_entrance ha hB hY
  obtain ⟨s,V,hs,hV,hn⟩ := nonlinear_entrance ha hB hY hh
  refine ⟨min r s,max U V,lt_min hr hs,lt_max_of_lt_left hU,?_⟩
  filter_upwards [hl,hn,eta_small] with η h₁ h₂ he
  exact ⟨⟨h₁.1,fun u hu x hx => (h₁.2 u hu x hx).mono he.1 (min_le_left ..) (le_max_left ..)⟩,
    fun χ hc => ⟨(h₂ χ hc).1,fun u hu A hA x hx hx' =>
      ((h₂ χ hc).2 u hu A hA x hx hx').mono he.1 (min_le_right ..) (le_max_right ..)⟩⟩

end Late
end DelayedHopf
