module

public import HopfSolutions.Proof.BranchAmplitude

/-! Evaluate the analytic scale factor and the polar remainder at the unshifted argument. -/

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


def factor (a : Data) (w : ℂ) := cbrt (w*Sector.step a w)

lemma factor_eq (ha : a.Valid) (hp : 0 < P) (hq : 0 < Q) (hT : T = blowup P Q)
    (hx : x = inv a T) (hw : w ≠ 0) (hs : Sector.step a w ≠ 0) :
    argMap P Q (T-productTime a (Sector.time a x w)) =
      scaleFactor a P Q * factor a w := by
  have ht : 0 < T := hT.symm ▸ (Clock.positive hp.le hq.le (add_pos hp hq))
  have hm := mul_pos (mul_pos zero_lt_two ha.M_pos) ht
  rw [scaleFactor,Geometry.duration_eq hp hq,← hT,Sector.diff_eq ha ht hx,
    argMap,argMap,cbrt_scale hm (mul_ne_zero hw hs),factor]
  rw [show (2:ℂ)*a.M*T = ((2*a.M*T:ℝ):ℂ) by push_cast; rfl,cbrt_real hm]
  ring

def excess (a : Data) (η χ : ℝ) (X : Space) (w : ℂ) (j : Channel) (i : Side) :=
  beta (Sector.signed j χ)/2 *
    (corr i (jump a η X * factor a w) - Complex.log (Sector.step a w)) -
    Sector.lam a (Sector.signed j a.p)*w

lemma polar_value (ha : a.Valid) (h : Exact a δ)
    (hA : CarrierPair a η χ A) (hW : ContinuedFamily a η χ A W)
    (hp : 0 < intensity a η X .plus) (hq : 0 < intensity a η X .minus)
    (hw : w ≠ 0) (hs : Sector.step a w ≠ 0)
    (hb : |w.arg| ≤ π-θ) (hθ : |(Sector.step a w).arg| < θ)
    (he : ‖jump a η X * factor a w‖ < δ) :
    onBranch a η X (Sector.time a (tx a η X) w) ∧
    ∀ j i, extended a W X (Sector.time a (tx a η X) w) j i =
      diagonal a η χ X w j i * Complex.exp (excess a η χ X w j i) := by
  have ht : 0 < Sector.T a η X := Clock.positive hp.le hq.le (add_pos hp hq)
  have hx : tx a η X = inv a (Sector.T a η X) := tx_def (add_pos hp hq).ne'
  obtain ⟨hv,hl⟩ := Sector.time_log ha ht hx hw hs hb hθ
  have hg := factor_eq ha hp hq rfl hx hw hs
  unfold intensity at hg
  unfold Sector.T at hl
  refine ⟨Or.inr hv,fun j i => ?_⟩
  have hh := match_factor ha h hA hW (X := X) rfl rfl hp hq rfl rfl hw rfl hv
    (by rw [hg]; exact he) j i
  dsimp only at hh
  rw [hh,hg,hl]
  congr 2
  unfold Sector.defect Sector.error excess jump intensity
  ring


lemma step_regular (a : Data) : AnalyticAt ℂ (Sector.step a) 0 := by
  unfold Sector.step; fun_prop

lemma term_regular (a : Data) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C > (0:ℝ), ∃ R > (0:ℝ), ∀ w : ℂ, ‖w‖ ≤ R →
    Sector.step a w ≠ 0 ∧ |(Sector.step a w).arg| < θ ∧
    AnalyticAt ℂ (fun v => Complex.log (Sector.step a v)) w ∧
    ‖Complex.log (Sector.step a w)‖ ≤ C * ‖w‖ ∧
    (w ≠ 0 → |w.arg| ≤ π-θ → AnalyticAt ℂ (factor a) w ∧
      ‖factor a w‖ ≤ cube (‖w‖*2)) := by
  obtain ⟨C,hC,he⟩ := Sector.unit_bounds a hθ
  have h₀ : AnalyticAt ℂ (fun v => Complex.log (Sector.step a v)) 0 :=
    (Geometry.log_analytic (by simp : Sector.step a 0 ∈ Complex.slitPlane)).comp
      (f := Sector.step a) (step_regular a)
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp
    (he.and (h₀.eventually_analyticAt.and (step_regular a).eventually_analyticAt))
  refine ⟨C,hC,R/2,half_pos hR,?_⟩
  intro w hw
  obtain ⟨⟨hn,ha,hm,hl⟩,hd,hf⟩ := hr (show w ∈ Metric.ball (0:ℂ) R by
    rw [Metric.mem_ball,dist_zero_right]; linarith)
  refine ⟨hn,ha,hd,hl,?_⟩
  intro hw hg
  have hp := (abs_add_le w.arg (Sector.step a w).arg).trans_lt
    ((add_lt_add_of_le_of_lt hg ha).trans_eq (sub_add_cancel π θ))
  have hu : w * Sector.step a w ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_,mul_ne_zero hw hn⟩
    rw [← Complex.log_im,Complex.log_mul hw hn ⟨(abs_lt.mp hp).1,(abs_lt.mp hp).2.le⟩,
      Complex.add_im,Complex.log_im,Complex.log_im]
    exact (abs_lt.mp hp).2.ne
  refine ⟨(cbrt_analytic hu).comp (f := fun w => w*Sector.step a w) (analyticAt_id.mul hf),?_⟩
  rw [factor,cbrt_norm (mul_ne_zero hw hn),norm_mul]
  exact cube_le (by positivity) (mul_le_mul_of_nonneg_left hm (norm_nonneg _))

lemma corr_regular :
    ∃ L > (0:ℝ), ∃ R > (0:ℝ), ∀ z : ℂ, ‖z‖ ≤ R →
      ∀ i, AnalyticAt ℂ (corr i) z ∧ ‖corr i z‖ ≤ L * ‖z‖ := by
  obtain ⟨b,hb,hu⟩ := local_bound (corr_reg .plus).differentiableAt (corr_zero _)
  obtain ⟨c,hc,hv⟩ := local_bound (corr_reg .minus).differentiableAt (corr_zero _)
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp ((hu.and hv).and
    ((corr_reg .plus).eventually_analyticAt.and (corr_reg .minus).eventually_analyticAt))
  refine ⟨b+c,by positivity,r/2,half_pos hr,?_⟩
  intro z hz i
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h (show z ∈ Metric.ball (0:ℂ) r by
    rw [Metric.mem_ball,dist_zero_right]; linarith)
  rw [add_mul]
  cases i
  · exact ⟨h₃,h₁.trans (le_add_of_nonneg_right (by positivity))⟩
  · exact ⟨h₄,h₂.trans (le_add_of_nonneg_left (by positivity))⟩

end Branch
end DelayedHopf
