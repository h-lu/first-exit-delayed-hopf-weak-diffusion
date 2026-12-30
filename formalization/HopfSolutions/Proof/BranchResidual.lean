module

public import HopfSolutions.Proof.BranchLocal

/-! An analytic expression shared by the two orderings and by equal nonzero inputs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Branch

open Hyperbolic Slit Carrier

variable {a : Data} {η χ χ₀ c B T b x P Q : ℝ} {z w v : ℂ} {i : Side} {u : State}


lemma unit3_neg (z : ℂ) : unit3 (-z) = unit3 z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [unit3,unit3,ite_eq_right hz,ite_eq_right (neg_ne_zero.mpr hz),f,f,Complex.sinh_neg]
  ring

lemma coord_neg (z : ℂ) : coord (-z) = -coord z := by simp [coord,unit3_neg]

lemma inverse_neg : ∀ᶠ w in 𝓝 (0:ℂ), inverse (-w) = -inverse w := by
  have hi : Tendsto (fun w => -inverse w) (𝓝 0) (𝓝 0) := by
    simpa using inverse_reg.continuousAt.tendsto.neg
  have hr : ∀ᶠ w in 𝓝 (0:ℂ), coord (inverse w) = w := by
    have h := coord_reg.hasStrictDerivAt.eventually_right_inverse coord_deriv
    rw [coord_zero] at h
    exact h
  filter_upwards [hi.eventually inverse_left,hr] with w hw he
  rwa [coord_neg,he] at hw

lemma ratio_neg (i : Side) (z : ℂ) : ratioAt i (-z) = ratioAt i.other z := by
  have hh (v : ℂ) : unit1 (-v) = unit1 v := by simp [unit1,unit3_neg]
  have he : dir i.other = -dir i := by cases i <;> simp [dir,Side.other]
  simp [ratioAt,unit3_neg,neg_div,hh,he]

lemma ratio_reg (i : Side) : AnalyticAt ℂ (ratioAt i) 0 := by
  have h : AnalyticAt ℂ (fun z => unit1 (z/2)) 0 :=
    AnalyticAt.comp (g := unit1) (f := fun z : ℂ => z/2)
      (by simpa using unit1_analytic) (by fun_prop)
  have he : AnalyticAt ℂ (fun z => Complex.exp (dir i * (z/2))) 0 := by fun_prop
  exact (he.mul unit3_analytic).div (h.pow 3) (by simp)

def corr (i : Side) (z : ℂ) := Complex.log (ratioAt i (inverse z))

@[simp] lemma corr_zero (i : Side) : corr i 0 = 0 := by simp [corr]

lemma corr_reg (i : Side) : AnalyticAt ℂ (corr i) 0 := by
  have h : AnalyticAt ℂ (fun z => ratioAt i (inverse z)) 0 :=
    AnalyticAt.comp (g := ratioAt i) (f := inverse) (by simpa using ratio_reg i) inverse_reg
  exact (Geometry.log_analytic (by simp : ratioAt i (inverse 0) ∈ Complex.slitPlane)).comp
    (f := fun z => ratioAt i (inverse z)) h

lemma corr_neg : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i, corr i (-z) = corr i.other z := by
  filter_upwards [inverse_neg] with z hz i
  rw [corr,corr,hz,ratio_neg]

lemma small_arg : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Complex.slitPlane, ‖cbrt w‖ < δ →
    inverse (cbrt w) = root w ∧ ∀ i, ‖root w‖ < π/4 ∧
    ‖Complex.log (ratioAt i (root w))‖ < π/4 ∧ ratioAt i (root w) ≠ 0 := by
  obtain ⟨_,_,hl⟩ := log_uniform
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhdsWithin_iff.mp (root_eq.and hl)
  refine ⟨cube ε,cube_pos he,?_⟩
  intro w hw hm
  rw [cbrt_norm (Complex.slitPlane_ne_zero hw)] at hm
  have ht : ‖w‖ < ε := lt_of_not_ge fun hh => hm.not_ge (cube_le he.le hh)
  have h := hε ⟨by rwa [Metric.mem_ball,dist_zero_right],hw⟩
  exact ⟨h.1,fun i => ⟨(h.2 i).1,(h.2 i).2.1,(h.2 i).2.2.1⟩⟩


def argMap (p q d : ℂ) := (p-q) * cbrt d / cbrt (p*q)

lemma swap_arg (p q d : ℂ) : argMap q p d = -argMap p q d := by
  rw [argMap,argMap,mul_comm q p,← neg_div,← neg_mul,neg_sub]

lemma arg_eq (hq : 0 < Q) (ho : Q < P) (hv : v ∈ slit T) :
    argMap P Q (T-v) = cbrt (arg (scale P Q) T v) := by
  have hp := hq.trans ho
  have hd := sub_pos.mpr ho
  have hr : 0 < (P-Q)^3/(P*Q) := by positivity
  have he : arg (scale P Q) T v = (( (P-Q)^3/(P*Q) : ℝ):ℂ) * (T-v) := by
    rw [arg,scale,J_sq hq ho,Complex.ofReal_div,Complex.ofReal_div,div_div_eq_mul_div,mul_comm,div_mul_eq_mul_div]
  have hc : cube ((P-Q)^3/(P*Q)) = (P-Q)/cube (P*Q) := by
    rw [show cube ((P-Q)^3/(P*Q)) = cube ((P-Q)^3)/cube (P*Q) from
      Real.div_rpow (pow_pos hd 3).le (mul_pos hp hq).le (1/3),cube_pow hd.le]
  rw [he,cbrt_scale hr (Complex.slitPlane_ne_zero (Slit.diff_mem hv)),hc,
    argMap,← Complex.ofReal_mul,cbrt_real (mul_pos hp hq)]
  push_cast
  ring

def Formula {u : State} {T : ℝ} (p : LogPair u T) (δ : ℝ) :=
  ∀ i, p.weight i = 1 ∧ ∀ v ∈ slit T, let s := argMap (‖u .plus‖^2:ℝ) (‖u .minus‖^2:ℝ) (T-v)
    ‖s‖ < δ → p.ell i v = Slit.ell 6 T v + corr i s

theorem formula_ordered : ∃ δ : ℝ, 0 < δ ∧
    (∀ w : ℂ, ‖w‖ < δ → ∀ i, corr i (-w) = corr i.other w) ∧
    ∀ {u : State} {T : ℝ}, 0 < ‖u .minus‖^2 → ‖u .minus‖^2 ≤ ‖u .plus‖^2 →
    T = blowup (‖u .plus‖^2) (‖u .minus‖^2) → ∃ p : LogPair u T, Formula p δ := by
  obtain ⟨d,hd,hd'⟩ := small_arg
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp corr_neg
  refine ⟨min d r,lt_min hd hr,fun w hw => hr' (by rw [Metric.mem_ball,dist_zero_right]
                                                   exact (lt_min_iff.mp hw).2),?_⟩
  intro u T hq ho ht
  rcases ho.eq_or_lt with he|he
  · have hu (i : Side) : ‖u i‖^2 = ‖u .plus‖^2 := by cases i; rfl; exact he
    refine ⟨equalPair (hq.trans_le ho) hu (ht.trans (congrArg _ he)) ,fun i => ⟨rfl,?_⟩⟩
    intro v hv
    dsimp only
    simp [equalPair,argMap,he]
  refine ⟨mixedPair hq he rfl rfl ht,fun i => ⟨rfl,?_⟩⟩
  intro v hv
  dsimp only
  rw [arg_eq hq he hv]
  intro hm
  have hb := scale_pos hq he
  obtain ⟨hu,hc⟩ := hd' _ (arg_mem hb hv) (lt_min_iff.mp hm).1
  obtain ⟨h₁,h₂,h₃⟩ := hc i
  rw [corr,hu,← sub_eq_iff_eq_add']
  exact exp_eq_small ((exp_correction hb hv i).trans (Complex.exp_log h₃).symm)
    (phase_control hb hv i h₁ h₂)


theorem formula : ∃ δ : ℝ, 0 < δ ∧
    ∀ {u : State} {T : ℝ}, 0 < ‖u .plus‖^2 → 0 < ‖u .minus‖^2 →
    T = blowup (‖u .plus‖^2) (‖u .minus‖^2) → ∃ p : LogPair u T, Formula p δ := by
  obtain ⟨δ,hd,hc,h⟩ := formula_ordered
  refine ⟨δ,hd,?_⟩
  intro u T hp hq ht
  rcases le_total (‖u .minus‖^2) (‖u .plus‖^2) with ho|ho
  · exact h hq ho ht
  obtain ⟨p,hp⟩ := h (u := fun i => u i.other) hp ho (ht.trans (blowup_comm _ _))
  refine ⟨p.swap,fun i => ⟨(hp i.other).1,?_⟩⟩
  intro v hv
  dsimp only
  intro hm
  have hl := (hp i.other).2 v hv
  dsimp only [Side.other] at hl
  rw [swap_arg,norm_neg,hc _ hm] at hl
  cases i <;> exact hl hm

end Branch
end DelayedHopf
