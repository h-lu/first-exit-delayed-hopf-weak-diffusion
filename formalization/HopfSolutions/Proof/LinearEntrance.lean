module

public import HopfSolutions.Proof.History
public import HopfSolutions.Proof.SectionNorm

/-! Linear half of Proposition 2.2, uniform in the bounded real section center. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Initial


open Band
variable {a : Data}

lemma strip_subset {x B Y₀ w : ℝ} (hx : |x| ≤ B) {z : ℂ} (hz : z ∈ strip x Y₀ w) :
    ‖z‖ ≤ B+Y₀+2*w := by
  have hy := abs_lt.mp hz.1
  apply (Complex.norm_le_abs_re_add_abs_im z).trans
  have hb := abs_le.mp hx
  have hu : |z.re| ≤ B+w := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith [hz.2]

lemma window_real (ha : a.Valid) {B : ℝ} :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ t : ℝ, |t| ≤ B*L η → slow a η t ∈ a.window := by
  filter_upwards [near_section ha B] with η h t ht
  have hu := (h t (by simpa [Real.norm_eq_abs])).1
  rw [section_real,Complex.ofReal_re] at hu
  exact ⟨by linarith [ha.T_pos,hu.1,ha.p_pos],by linarith [hu.2,ha.p_pos]⟩

theorem linear_entrance (ha : a.Valid) {B Y₀ : ℝ} (hB : 0 < B) (hY : 0 ≤ Y₀) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      WellPosed a η 0 ∧ ∀ u, Mild a η 0 u → ∀ x : ℝ, |x| ≤ B →
        EntranceAt a η u (freeWaves a η) x Y₀ r K := by
  let R := B+Y₀+2*1
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨r,U,hr,hU,h⟩ := packet_estimate ha hR
  obtain ⟨C,hC,hc⟩ := history ha hB
  let V := 3*U*mass r*(1+firstMass r)
  refine ⟨r/2,max C V,half_pos hr,lt_max_of_lt_left hC,?_⟩
  filter_upwards [h,hc,eta_small,window_real (B := R) ha,exp_N ha hr 3] with η hp hu he hw hd
  refine ⟨linear_wellPosed ha he.1, fun u hm x hx => ?_⟩
  have hh : slow a η x ≤ slow a η B := (slow_mono he.1).monotone ((le_abs_self _).trans hx)
  refine ⟨fun s hs => (hu u hm s ⟨hs.1,hs.2.trans hh⟩).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _)),
    linearTrace a η,free a η,1,⟨zero_lt_one,fun j => (trace_entire a η j).mono (subset_univ _),?_⟩,
    fun i => ⟨(free_entire a η i).differentiableOn.analyticOnNhd isOpen_univ |>.mono
      (subset_univ _),fun _ _ _ => rfl⟩,fun z hz => ?_⟩
  · intro t ht
    have ht' : |t| ≤ R := by
      unfold R
      have := abs_lt.mp ht
      have := abs_le.mp hx
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hs := hw t (ht'.trans (le_mul_of_one_le_right hR.le he.2.2.1))
    refine ⟨hs,fun j => ?_⟩
    rw [hm.linear he.1 hs,linearTrace,section_real,exact_linear he.1]
  · exact ((hp z (strip_subset hx hz)).section_norm hr hU ⟨he.1,he.2.1⟩ hd).mono
      he.1 le_rfl (le_max_right ..)

end Initial
end DelayedHopf
