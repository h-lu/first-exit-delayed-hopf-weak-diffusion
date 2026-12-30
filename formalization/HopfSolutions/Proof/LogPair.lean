module

public import HopfSolutions.Proof.BranchRange
public import HopfSolutions.Proof.BoundedPair
public import HopfSolutions.Proof.Corrector

/-! Recovering the two incoming factors from logarithms of the products. A zero weight allows an identically zero field. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Slit

open Carrier

variable {T : ℝ} {v : ℂ} {u : State}

lemma open_slit (T : ℝ) : IsOpen (slit T) :=
  (isOpen_ne_fun Complex.continuous_im (continuous_const (y := (0:ℝ)))).union
    (isOpen_lt Complex.continuous_re continuous_const)

lemma mem_zero (h : 0 < T) : (0:ℂ) ∈ slit T := Or.inr h

lemma mem_left {v : ℝ} (hv : v < T) : (v:ℂ) ∈ slit T := Or.inr hv

lemma mem_conj (hv : v ∈ slit T) : conj v ∈ slit T := by
  simpa [slit] using hv

lemma diff_mem (hv : v ∈ slit T) : (T:ℂ) - v ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_sub,neg_ne_zero,sub_pos,or_comm]
  exact hv

structure LogPair (u : State) (T : ℝ) where
  pos : 0 < T
  weight : State
  ell : Factors
  prod : Factors
  exp_eq : ∀ i, ∀ v ∈ slit T, weight i * Complex.exp (ell i v) = prod i v
  init : ∀ i, prod i 0 = (‖u i‖ : ℂ)^2
  reflect : ∀ i, ∀ v ∈ slit T, ell i (conj v) = conj (ell i v)
  deriv : ∀ i, ∀ v ∈ slit T, HasDerivAt (ell i) (2 * (prod i v + 2 * prod i.other v)) v
  blows : Tendsto (fun v : ℝ => ‖prod .plus v + prod .minus v‖) (𝓝[<] T) atTop

namespace LogPair

variable (p : LogPair u T) (χ : ℝ) (i : Side)

def wave : Factors := fun j w => u j * Complex.exp
  (beta χ / 2 * (p.ell j w - p.ell j 0))

lemma wave_init : p.wave χ i 0 = u i := by simp [wave]

lemma wave_deriv (hv : v ∈ slit T) :
    HasDerivAt (p.wave χ i)
      (beta χ * p.wave χ i v * (p.prod i v + 2 * p.prod i.other v)) v := by
  convert ((((p.deriv i v hv).sub_const (p.ell i 0)).const_mul (beta χ / 2)).cexp.const_mul
    (u i)) using 1
  · rfl
  unfold wave
  ring

lemma analytic : AnalyticOnNhd ℂ (p.wave χ i) (slit T) :=
  DifferentiableOn.analyticOnNhd (fun _ h =>
    (p.wave_deriv χ i h).differentiableAt.differentiableWithinAt) (open_slit T)

lemma prod_wave (hv : v ∈ slit T) : prodWave (p.wave χ) i v = p.prod i v := by
  have h0 : conj (p.ell i 0) = p.ell i 0 := by
    rw [← p.reflect i 0 (mem_zero p.pos),map_zero]
  unfold prodWave wave
  rw [map_mul,← Complex.exp_conj,map_mul,map_div₀,map_ofNat,map_sub,p.reflect i v hv,
    starRingEnd_self_apply,h0,mul_mul_mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,← Complex.exp_add,← p.init i]
  rw [show beta χ / 2 * (p.ell i v - p.ell i 0) +
    conj (beta χ) / 2 * (p.ell i v - p.ell i 0) = p.ell i v - p.ell i 0 by
      linear_combination ((p.ell i v - p.ell i 0)/2) * beta_sum χ]
  rw [← p.exp_eq i 0 (mem_zero p.pos),← p.exp_eq i v hv,mul_assoc,
    ← Complex.exp_add,add_sub_cancel]

lemma prod_deriv (hv : v ∈ slit T) :
    HasDerivAt (prodWave (p.wave χ) i)
      (2 * p.prod i v * (p.prod i v + 2 * p.prod i.other v)) v := by
  have e : prodWave (p.wave χ) i =ᶠ[𝓝 v] fun w => p.weight i * Complex.exp (p.ell i w) := by
    filter_upwards [(open_slit T).mem_nhds hv] with w hw
    rw [p.prod_wave χ i hw,p.exp_eq i w hw]
  apply HasDerivAt.congr_of_eventuallyEq _ e
  convert (p.deriv i v hv).cexp.const_mul (p.weight i) using 1
  rw [← mul_assoc,p.exp_eq i v hv]
  ring

lemma real_prod (W : Factors) (i : Side) (s : ℝ) :
    prodWave W i (-(s:ℂ)) = (‖W i (-s)‖:ℂ)^2 := by
  simp only [prodWave,map_neg,Complex.conj_ofReal,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_pow]

def physical (s : ℝ) : State := fun j => p.wave χ j (-s)

lemma from_zero : Flow.From (rhs χ) u (p.physical χ) := by
  constructor
  · apply tendsto_pi_nhds.mpr
    intro j
    have h := (p.wave_deriv χ j (mem_zero p.pos)).continuousAt
    have ht := (h.tendsto.comp (show Tendsto (fun s : ℝ => -(s:ℂ)) (𝓝[>] 0) (𝓝 0) by
      simpa using (Complex.continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.neg))
    rw [wave_init] at ht
    exact ht
  intro s hs
  rw [hasDerivAt_pi]
  intro j
  have hv : -(s:ℂ) ∈ slit T := by
    rw [← Complex.ofReal_neg]
    exact mem_left ((neg_neg_of_pos hs).trans p.pos)
  have hd := p.wave_deriv χ j hv
  rw [← p.prod_wave χ j hv, ← p.prod_wave χ j.other hv,real_prod,real_prod] at hd
  have he := hd.scomp s ((hasDerivAt_id' s).ofReal_comp.neg)
  convert he using 1
  · rfl
  simp [rhs,intensity,physical]

lemma continued {a : Data} {η : ℝ} {A : Waves} {X : Space} (ha : a.Valid)
    (h : CarrierPair a η χ A) (q : LogPair (initial a η X) T) :
    Continued a η χ A X T (q.wave χ) := by
  constructor
  · refine fun j => ⟨q.analytic χ j, q.wave_init χ j, ?_, ?_⟩
    · intro t
      have he := Flow.From.unique (smooth χ) (inward χ) (q.from_zero χ)
        (reduced_solution ha h X) (r_pos ha t)
      rw [Function.comp_apply,inv_r ha] at he
      rw [product_eq]
      exact congrFun he j
    intro v hv
    dsimp only
    rw [q.prod_wave χ j hv, q.prod_wave χ j.other hv]
    exact ⟨q.wave_deriv χ j hv, q.prod_deriv χ j hv⟩
  apply q.blows.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  rw [q.prod_wave χ _ (mem_left hv),q.prod_wave χ _ (mem_left hv)]

def swap (p : LogPair (fun i => u i.other) T) : LogPair u T where
  pos := p.pos
  weight i := p.weight i.other
  ell i := p.ell i.other
  prod i := p.prod i.other
  exp_eq i := p.exp_eq i.other
  init i := by cases i <;> exact p.init _
  reflect i := p.reflect i.other
  deriv i := p.deriv i.other
  blows := by simpa only [Side.other,add_comm] using p.blows

end LogPair

end Slit
end DelayedHopf
