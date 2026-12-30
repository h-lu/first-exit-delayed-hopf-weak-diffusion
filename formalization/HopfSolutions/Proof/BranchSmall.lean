module

public import HopfSolutions.Proof.BranchFactor

/-! Uniform relative polar error throughout a spatial disk for every gap in a cone. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Branch

open Hyperbolic Slit Carrier

variable {a : Data} {η χ χ₀ c B T b x P Q : ℝ} {z w v : ℂ} {i : Side} {u : State}

variable {X : Space} {A : Waves} {W : Space → Factors} {F G : Factors} {δ : ℝ}

open DiskFlow Taylor
variable {k K r R H s l : ℝ} {p q : ℂ} {α β' : ℂ → ℂ} {j : Channel}

open Passage
variable {R₀ θ A₀ D ε : ℝ} {f g : ℝ → ℂ} {t d : ℂ}


def fee (a : Data) (χ₀ K B C : ℝ) :=
  (1+χ₀)*(B*(K*cube 4)+C*2) + ‖a.lam‖*2

structure Small (a : Data) (χ₀ K B C δ θ r : ℝ) : Prop where
  pos : 0 < r
  one : r ≤ 1
  cf : 0 < C
  log : 0 < B
  exact : Exact a δ
  angle : ∀ w : ℂ, w ≠ 0 → inside a w → |w.arg| ≤ π-θ
  low : ∀ w : ℂ, ‖w‖ ≤ 2*r →
    Sector.step a w ≠ 0 ∧ |(Sector.step a w).arg| < θ ∧
    AnalyticAt ℂ (fun v => Complex.log (Sector.step a v)) w ∧
    ‖Complex.log (Sector.step a w)‖ ≤ C * ‖w‖ ∧
    (w ≠ 0 → |w.arg| ≤ π-θ → AnalyticAt ℂ (factor a) w ∧ ‖factor a w‖ ≤ cube (‖w‖*2))
  within : K * (cube 4 * cube r) < δ
  high : ∀ w : ℂ, ‖w‖ ≤ K * (cube 4 * cube r) →
      ∀ i, AnalyticAt ℂ (corr i) w ∧ ‖corr i w‖ ≤ B * ‖w‖
  bill : fee a χ₀ K B C * cube r ≤ 1

theorem small_exists (ha : a.Valid) (χ₀ K : ℝ) :
    ∃ B C δ θ R : ℝ, 0 < B ∧ 0 < C ∧ 0 < R ∧ ∀ r ∈ Ioc 0 R, Small a χ₀ K B C δ θ r := by
  obtain ⟨θ,hθ,hy⟩ := cone_angle ha
  obtain ⟨C,hC,v,hv,hv'⟩ := term_regular a hθ.1
  obtain ⟨B,hB,w,hw,hw'⟩ := corr_regular
  obtain ⟨δ,hδ,he⟩ := exact_family ha
  have hl : Tendsto cube (𝓝 0) (𝓝 0) := by
    change Tendsto (fun x : ℝ => x ^ (1/3:ℝ)) _ _
    simpa [Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (1/3) (Or.inr (by norm_num))).tendsto
  have ht := (hl.const_mul (cube 4)).const_mul K
  have hs := hl.const_mul (fee a χ₀ K B C)
  simp only [mul_zero] at ht hs
  obtain ⟨s,hs',hq⟩ := Metric.mem_nhds_iff.mp
    ((ht.eventually (gt_mem_nhds hδ)).and ((ht.eventually (ge_mem_nhds hw)).and
      (hs.eventually (ge_mem_nhds zero_lt_one))))
  let R := min 1 (min (s/2) (v/2))
  refine ⟨B,C,δ,θ,R,hB,hC,by unfold R; positivity,?_⟩
  intro r hr
  obtain ⟨h1,h2,h3⟩ := hq (show r ∈ Metric.ball (0:ℝ) s by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hr.1]
    exact (hr.2.trans ((min_le_right ..).trans (min_le_left ..))).trans_lt (half_lt_self hs'))
  have hm : r ≤ v/2 := hr.2.trans ((min_le_right ..).trans (min_le_right ..))
  exact ⟨hr.1,hr.2.trans (min_le_left ..),hC,hB,he,hy,fun _ hg =>
    hv' _ (hg.trans (by linarith)),h1,fun _ hg => hw' _ (hg.trans h2),h3⟩


variable {C : ℝ}

lemma Small.factor_disk (hs : Small a χ₀ K B C δ θ r) (hw : Cone a r z)
    (hf : Disk R (a.p/8*r) (fun x => f x-z)) :
    Disk R (cube 4*cube r) (fun x => factor a (f x)) := by
  apply hf.shift (φ := factor a) (f := f)
  intro w h
  obtain ⟨ht,hu,_,hg⟩ := hw.safe h
  have hn := Complex.slitPlane_ne_zero ht
  obtain ⟨hc,hb⟩ := (hs.low w hg).2.2.2.2 hn (hs.angle _ hn hu)
  rw [← cube_mul (by norm_num) hs.pos.le]
  exact ⟨hc,hb.trans (cube_le (by positivity) (by linarith))⟩

lemma Small.excess_disk (hs : Small a χ₀ K B C δ θ r) (h : Inputs a η X R₀ K)
    (hc : |χ| ≤ χ₀) (hR : R ≤ R₀) (hw : Cone a r z)
    (hf : Disk R (a.p/8*r) (fun x => f x-z)) (j : Channel) (i : Side) :
    Disk R (fee a χ₀ K B C*cube r)
      (fun x => excess a η χ (X+(x:Space)) (f x) j i) := by
  have hu := (h.arg.mono hR le_rfl).mul (hs.factor_disk hw hf)
  have hj := hu.apply (φ := corr i) (B := B * (K * (cube 4*cube r))) fun w hh =>
    ⟨(hs.high w hh i).1,(hs.high w hh i).2.trans (mul_le_mul_of_nonneg_left hh hs.log.le)⟩
  have ht := (hw.disk_norm hf).apply (φ := fun v => Complex.log (Sector.step a v))
    (B := C*(2*r)) fun w hh =>
      ⟨(hs.low w hh).2.2.1,(hs.low w hh).2.2.2.1.trans (mul_le_mul_of_nonneg_left hh hs.cf.le)⟩
  have hh := ((hj.sub ht).scale (beta (Sector.signed j χ)/2)).sub
    ((hw.disk_norm hf).scale (Sector.lam a (Sector.signed j a.p)))
  apply hh.mono le_rfl
  rw [Sector.norm_lam,fee,add_mul,mul_assoc (1+χ₀),add_mul (B*(K*cube 4))]
  have hq := (abs_nonneg _).trans hc
  have hi := le_cube hs.pos hs.one
  have hK := h.cap
  have hB := hs.log
  have hC := hs.cf
  have hr := hs.pos
  have h4 := cube_pos (by norm_num : 0 < (4:ℝ))
  have h5 := cube_pos hr
  apply add_le_add
  · rw [mul_assoc C,mul_assoc B,mul_assoc K]
    gcongr
    exact Sector.norm_beta hc j
  · rw [mul_assoc ‖a.lam‖]
    gcongr


lemma Small.polar (hs : Small a χ₀ K B C δ θ r) (h : Inputs a η X R₀ K)
    (hA : CarrierPair a η χ A) (hW : ContinuedFamily a η χ A W)
    (hR : R ≤ R₀) (hw : Cone a r z)
    (hf : Disk R (a.p/8*r) (fun x => f x-z)) {y : ℝ} (hy : |y| ≤ R) :
    let Y := X + (y:Space)
    let t := Sector.time a (tx a η Y) (f y)
    onBranch a η Y t ∧ ∀ j i, extended a W Y t j i =
      diagonal a η χ Y (f y) j i * Complex.exp (excess a η χ Y (f y) j i) := by
  have hu := (h.arg.mono hR le_rfl).mul (hs.factor_disk hw hf)
  obtain ⟨ht,hv,_,hg⟩ := hw.safe (hf.real_le hy)
  have hn := Complex.slitPlane_ne_zero ht
  exact polar_value h.valid hs.exact hA hW (h.alive _ (hy.trans hR) _) (h.alive _ (hy.trans hR) _)
    hn (hs.low _ hg).1 (hs.angle _ hn hv) (hs.low _ hg).2.1 ((hu.real_le hy).trans_lt hs.within)

lemma exp_error {c : ℝ} (hf : Disk R c f) (hc : c ≤ 1) :
    Disk R (2*c) (fun x => Complex.exp (f x)-1) := by
  apply hf.apply (φ := fun w => Complex.exp w - 1)
  intro w hw
  exact ⟨by fun_prop,(Complex.norm_exp_sub_one_le (hw.trans hc)).trans
    (mul_le_mul_of_nonneg_left hw zero_le_two)⟩

end Branch
end DelayedHopf
