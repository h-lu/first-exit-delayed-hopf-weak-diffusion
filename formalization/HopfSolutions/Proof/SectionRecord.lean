module

public import HopfSolutions.Proof.SectionEquation

/-! One and the same physical trace supplies analytic wall data, the incident estimates, and the differential equation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Section

open Contour Cells Late

variable {a : Data} {η B e χ h x Y w r K : ℝ} {F u : Trace} {t z : ℂ} {S : Set ℂ}
open DiskFlow
structure Record (a : Data) (η χ x Y w r K : ℝ) (v : Trajectory) (A : Waves) (F : Trace)
    (U : Pair) : Prop where
  extension : Extension a η v x Y w F
  carrier : ∀ i, AnalyticOnNhd ℂ (U i) (strip x Y w) ∧
      ∀ t : ℝ, |t - x| < w → ∀ X, U i t X = A i t X
  norm : ∀ z ∈ strip x Y w, Initial.SectionNorm a η F U z r K
  size : ∀ z ∈ strip x Y w, ∀ j, ‖F z j‖ ≤ Real.sqrt η*K*E a η r j
  equation : ∀ z ∈ strip x Y w, ∀ j, HasDerivAt (fun t => F t j) (eqn a η χ F z j) z

variable {p : Wide.Params} {U : Pair} {v : Trajectory} {A : Waves}

lemma record (q : Wide.Solution a η B e χ h p U u)
    (hs : strong a η (p.r/64)) (hw : 0 < w) (hy : 0 ≤ Y)
    (hz : strip x Y w ⊆ region a η B e) (hx : slow a η e ∈ a.window)
    (hr : r ∈ Ioc 0 (p.r/32)) (hl : ∀ z ∈ strip x Y w, Initial.SectionNorm a η
      (Initial.linearTrace a η) (Initial.free a η) z (r/2) K)
    (hv : Mild a η (-beta χ) v) (hA : CarrierPair a η χ A) :
    Record a η χ x Y w (r/2) (max (p.uniform a B) (K+p.fee a B r)) v A (sectionTrace a η u) U := by
  have real_in (t : ℝ) (ht : |t-x| < w) : (t:ℂ) ∈ region a η B e :=
    hz ⟨ht,by simp only [Complex.ofReal_im,abs_zero]; positivity⟩
  refine ⟨⟨hw,q.analytic (strip_open x Y w) hz,?_⟩,?_,
    fun z ht => (q.transfer hs (hz ht) hr (hl z ht)).mono q.he le_rfl (le_max_right ..),
    ?_,fun z ht => physical_D q ht (strip_open x Y w) hz⟩
  · intro t ht
    have hh := real_in t ht
    have hs : slow a η t ∈ Icc (-a.T) (slow a η e) :=
      ⟨q.past.start.trans ((slow_iff a q.he).mpr hh.1),(slow_iff a q.he).mpr hh.2.1⟩
    refine ⟨⟨hs.1,hs.2.trans hx.2⟩,fun j => ?_⟩
    rw [(q.axis hx hv hs).1,sectionTrace,Function.comp_apply,Initial.section_real]
  · intro i
    exact ⟨(q.carriers.analytic i).mono (fun _ ht => (hz ht).2.1.trans_lt q.last),
      fun t ht => q.carriers.restrict A hA i t ((real_in t ht).2.1.trans q.last.le)⟩
  intro z ht j
  rw [show sectionTrace a η u z j = _ from (scaled_mul q.he a u z j).symm,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((q.fixed_bound (hz ht) j).trans
    (mul_le_mul (le_max_left ..) (E_mono (by linarith [hr.2,p.hr] : r/2 ≤ p.r/2) a η j)
      (E_pos ..).le (lt_max_of_lt_left (p.uniform_pos ..)).le)) (Real.sqrt_nonneg _)

theorem exists_record {χ₀ h₀ : ℝ} (hp₀ : 0 < χ₀) (ha : a.Valid) (hB : 0 < B) (hY : 0 ≤ Y)
    (hh : 0 < h₀) :
    ∃ w r K : ℝ, 0 < w ∧ 0 < r ∧ 0 < K ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ →
      ∀ v, Mild a η (-beta χ) v → ∀ A, CarrierPair a η χ A →
        ∀ x : ℝ, |x| ≤ B → x ≤ tStar a η-h₀ → ∃ F U, Record a η χ x Y w r K v A F U := by
  let H := apexTime a B Y
  let P := B+Y+2*1
  let h := h₀/4
  let w := min 1 h
  have hH : 0 < H := (show 0 < B+1 by positivity).trans_le (apexTime_lower ha B hY)
  have hP : 0 < P := by unfold P; positivity
  have hw : 0 < w := lt_min zero_lt_one (by unfold h; positivity)
  have hw₁ : w ≤ 1 := min_le_left ..
  obtain ⟨p,hp⟩ := Wide.frames hp₀ ha hH (show 0 < h by unfold h; positivity)
  obtain ⟨s,M,hs,hM,hm⟩ := Initial.packet_estimate ha hP
  let r := min s (p.r/32)
  have hr : 0 < r := lt_min hs (by have := p.hr; positivity)
  let V := 3*M*Initial.mass s*(1+Initial.firstMass s)
  have hk := p.uniform_pos a H
  refine ⟨w,r/2,max (p.uniform a H) (V+p.fee a H r),hw,half_pos hr,
    lt_max_of_lt_left hk,?_⟩
  filter_upwards [hp,hm,eta_small,Initial.window_real (B := P) ha,Initial.exp_N ha hs 3,
    eventually_strong ha (show 0 < p.r/64 by have := p.hr; positivity),
    left_bound ha B] with η hf hm he hv hd hs' hc χ hχ
  intro v hu A hA x hx hx'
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
  refine ⟨_,_,record q hs' hw hY (neighborhood ha hc hx hw₁) h₅ ⟨hr,min_le_right ..⟩
    (fun z hz => ?_) hu hA⟩
  have hz' : ‖z‖ ≤ P := (Initial.strip_subset hx hz).trans (by unfold P; linarith)
  exact ((hm z hz').section_norm hs hM q.carriers.small hd).mono q.he
    (div_le_div_of_nonneg_right (min_le_left ..) zero_le_two) le_rfl

end Section
end DelayedHopf
