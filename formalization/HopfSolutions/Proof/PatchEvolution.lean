module

public import HopfSolutions.Proof.ScaledDuhamel

/-! Horizontal equation for a holomorphic profile with its exact Fourier-mode propagator. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Late


open Contour Initial Cells DiskFlow
variable {a : Data} {η B e l α h : ℝ} {t β : ℂ} {j : ℤ} {u : Trace}

lemma kernel_cont (a : Data) (η : ℝ) (j : ℤ) (t : ℂ) (α : ℝ) :
    Continuous (kernel a η j t α) := by
  unfold kernel
  exact (Iteration.K_cont ..).comp (by unfold sectionTime back; fun_prop)

lemma generator_cont (a : Data) (η : ℝ) (j : ℤ) :
    Continuous (generator a η j) := by unfold generator sectionTime; fun_prop

lemma kernel_deriv (he : 0 < η) (a : Data) (j : ℤ) (t : ℂ) (y : ℝ) :
    HasDerivAt (kernel a η j t 0)
      (kernel a η j t 0 y * generator a η j (back t 0 y)) y := by
  have hd : HasDerivAt (fun w => back t 0 w) (-1) y := by
    simpa [back,Contour.along] using! (hasDerivAt_id' y).ofReal_comp.const_sub t
  have he' := Complex.ofReal_ne_zero.mpr he.ne'
  have hb := ((hd.const_mul ((η:ℂ)^3)).const_add (s₀ a η:ℂ)).sub_const (zeta a η j)
  have hc := (((hb.div_const ((η:ℂ)^2)).pow 2).div_const 2).const_sub
    (quad a η j (sectionTime a η t))
  have hz : HasDerivAt (fun w => quad a η j (sectionTime a η t) -
      quad a η j (sectionTime a η (back t 0 w))) (generator a η j (back t 0 y)) y := by
    convert hc using 1
    · rfl
    unfold generator sectionTime
    norm_num
    field_simp
  exact hz.cexp

lemma step_integrable (ha : a.Valid) (he : 0 < η) (hb : Apex a (slow a η B))
    (hg : 0 ≤ Iteration.gate a η) (hf : Approximable (slab a η B e) (Cells.forcing β u j))
    (ht : t ∈ region a η B e) (hα : |α| ≤ a.q) (hl : l ∈ Icc 0 (t.re-cut a η)) :
    IntervalIntegrable (integrand a η β u j t α) volume 0 l := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hl.1]
  have hh : ContinuousOn (fun y => Cells.forcing β u j (sectionTime a η (back t α y)))
      (Icc 0 l) := by
    exact hf.continuousOn.comp (by unfold sectionTime back; fun_prop)
      (fun _ hy => region_slab ha he hb hg (back_region ht hα ⟨hy.1,hy.2.trans hl.2⟩))
  have hi := ((continuousOn_const (c := (η:ℂ)^3 * Contour.along α)).mul ((kernel_cont a η j t α).continuousOn.mul hh)).div_const
      (eps η:ℂ)
  exact (hi.div_const (Real.sqrt η:ℂ)).congr (fun y _ => (scale_integrand he ..).symm)

lemma adjusted {g f : ℂ → ℂ} (he : 0 < η)
    (hd : ∀ z ∈ DiskFlow.half a η h, HasDerivAt g (f z) z)
    (ht : t ∈ DiskFlow.half a η h) (hl : 0 ≤ l) (j : ℤ) :
    let F := fun y => kernel a η j t 0 y *
      (generator a η j (back t 0 y)*g (back t 0 y) - f (back t 0 y))
    IntervalIntegrable F volume 0 l ∧
    (∫ y in (0:ℝ)..l, F y) = kernel a η j t 0 l*g (back t 0 l)-g t := by
  intro F
  have h₁ : AnalyticOnNhd ℂ g (DiskFlow.half a η h) := by
    apply DifferentiableOn.analyticOnNhd _ (half_open a η h)
    exact fun _ hz => (hd _ hz).differentiableAt.differentiableWithinAt
  have h₂ : ContinuousOn f (DiskFlow.half a η h) :=
    h₁.deriv.continuousOn.congr (fun z hz => (hd z hz).deriv.symm)
  have hm : MapsTo (back t 0) (uIcc 0 l) (DiskFlow.half a η h) := by
    rw [uIcc_of_le hl]
    intro y hy
    change _ < _ at ht ⊢
    rw [back_re]
    exact (sub_le_self _ hy.1).trans_lt ht
  have hc : Continuous (back t 0) := by unfold back; fun_prop
  have hi : IntervalIntegrable F volume 0 l :=
    ContinuousOn.intervalIntegrable ((kernel_cont ..).continuousOn.mul
      ((((generator_cont ..).comp hc).continuousOn.mul
        (h₁.continuousOn.comp hc.continuousOn hm)).sub (h₂.comp hc.continuousOn hm)))
  have hp (y : ℝ) (hy : y ∈ uIcc 0 l) :
      HasDerivAt (fun w => kernel a η j t 0 w*g (back t 0 w)) (F y) y := by
    have hb : HasDerivAt (fun w => back t 0 w) (-1) y := by
      simpa [back,Contour.along] using! (hasDerivAt_id' y).ofReal_comp.const_sub t
    convert (kernel_deriv he a j t y).mul ((hd _ (hm hy)).scomp y hb) using 1
    · rfl
    simp only [smul_eq_mul,Function.comp_apply]
    unfold F
    ring
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hp hi]
  simp [kernel,K,back]


def remainder (a : Data) (η χ : ℝ) (U : Pair) (u : Trace) (i : Side) (j : ℤ) (t : ℂ) :=
  -beta χ * (react (scaled a η u) t j - coeff (off a η j) (fundamental U i t)) +
    (generator a η j t - a.lam) * patch a η U t j

lemma evolution {χ r C : ℝ} {U : Pair} {i : Side}
    (ha : a.Valid) (hb : Apex a (slow a η B)) (hx : -a.T ≤ slow a η e)
    (hg : 0 ≤ Iteration.gate a η) (hc : CarrierData a η χ h r C U)
    (hf : Approximable (slab a η B e) (Cells.forcing (-beta χ) u j))
    (ht : t ∈ region a η B e) (ht' : t ∈ DiskFlow.half a η h)
    (hi : index a η j = i.sign) (hl : l ∈ Icc 0 (t.re-cut a η)) :
    let v := difference a η U (Iteration.picard a η (-beta χ) u)
    v t j = kernel a η j t 0 l * v (back t 0 l) j +
      ∫ y in (0:ℝ)..l, kernel a η j t 0 y * remainder a η χ U u i j (back t 0 y) := by
  have he := hc.small.1
  have h₀ : |(0:ℝ)| ≤ a.q := by simpa using (q_pos ha).le
  have hf' := step_integrable ha he hb hg hf ht h₀ hl
  have hd := adjusted he (g := DiskFlow.correction a η U i (off a η j))
    (f := fun z => a.lam * DiskFlow.correction a η U i (off a η j) z -
      beta χ * coeff (off a η j) (fundamental U i z))
    (fun z hz => hc.ode z hz i _) ht' hl.1 j
  dsimp only
  rw [step_error he,step_error he,duhamel ha he hb hx hg hf ht h₀ hl]
  have hu := intervalIntegral.integral_add hf' hd.1
  rw [hd.2] at hu
  have hv : (∫ y in (0:ℝ)..l, kernel a η j t 0 y * remainder a η χ U u i j (back t 0 y)) =
      _ := Eq.trans (b := _) (intervalIntegral.integral_congr (fun y _ => by
        simp only [Pi.add_apply,integrand,Contour.along,Cells.forcing,remainder,patch_main hi,
          Complex.ofReal_zero,mul_zero,sub_zero,one_mul]
        ring)) hu
  rw [hv,patch_main hi,patch_main hi]
  ring

end Late
end DelayedHopf
