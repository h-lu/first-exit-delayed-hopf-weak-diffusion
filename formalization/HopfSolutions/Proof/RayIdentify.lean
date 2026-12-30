module

public import HopfSolutions.Proof.RayLimit

/-! Identification of the approximated integrals with the exact logarithms on the unslit disk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DiskFlow


open Carrier Slit

variable {u : State} {T D B : ℝ} {v : ℂ}

lemma ray_ftc {f g : ℂ → ℂ} (hf : ∀ w, ‖w‖ ≤ ‖v‖ → HasDerivAt f (g w) w)
    (hi : IntervalIntegrable (fun t => v * g (radial v t)) volume 0 1) :
    (∫ t in (0:ℝ)..1, v * g (radial v t)) = f v - f 0 := by
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s => f (radial v s)) (v * g (radial v t)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hr : HasDerivAt (radial v) v t := by
      simpa only [Complex.ofReal_one,mul_one] using!
        (hasDerivAt_id' t).ofReal_comp.const_mul v
    exact (hf _ (radial_le _ ht)).scomp t hr
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [radial]

def squares (u : State) : State := fun i => (‖u i‖:ℂ)^2

lemma norm_squares (u : State) (i : Side) : ‖squares u i‖ = ‖u i‖^2 := by
  simp [squares]

lemma disk_mem (h : ‖v‖ < T) : v ∈ slit T :=
  Or.inr ((Complex.re_le_norm _).trans_lt h)

def exactProd (p : LogPair u T) (v : ℂ) : State := fun i => prodWave (p.wave 0) i v

lemma exactProd_deriv (p : LogPair u T) (i) (hv : ‖v‖ < T) :
    HasDerivAt (fun z => exactProd p z i) (rhs (exactProd p v) i) v := by
  unfold rhs mix exactProd
  rw [p.prod_wave 0 i (disk_mem hv),p.prod_wave 0 i.other (disk_mem hv)]
  exact p.prod_deriv 0 i (disk_mem hv)

lemma exactProd_reg (p : LogPair u T) (hv : ‖v‖ < T) :
    Regular ‖v‖ (exactProd p) := by
  intro i z hz
  rw [Metric.mem_closedBall,dist_zero_right] at hz
  exact (exactProd_deriv p i (hz.trans_lt hv)).continuousAt.continuousWithinAt

lemma exactProd_fixed (p : LogPair u T) (hv : ‖v‖ < T) (i) :
    step (squares u) (exactProd p) v i = exactProd p v i := by
  have hh := ray_ftc (v := v)
    (fun w hw => exactProd_deriv p i (hw.trans_lt hv))
    (integrable (exactProd_reg p hv) le_rfl i)
  have h0 : exactProd p 0 i = squares u i :=
    (p.prod_wave 0 i (mem_zero p.pos)).trans (p.init i)
  rw [step,hh,h0,add_sub_cancel]

lemma log_identify (p : LogPair u T) (hv : ‖v‖ < T) (i) :
    action (exactProd p) v i = (p.ell i v - p.ell i 0)/2 := by
  have hd (w : ℂ) (hw : ‖w‖ ≤ ‖v‖) :
      HasDerivAt (fun z => p.ell i z / 2) (mix (exactProd p w) i) w := by
    have hs := disk_mem (hw.trans_lt hv)
    unfold mix exactProd
    rw [p.prod_wave 0 i hs,p.prod_wave 0 i.other hs]
    convert (p.deriv i w hs).div_const 2 using 1
    ring
  rw [action,ray_ftc hd (act_integrable (exactProd_reg p hv) le_rfl i),sub_div]

def factor (χ : ℝ) (u w : State) (v : ℂ) (i : Side) :=
  u i * Complex.exp (beta χ * integral w v i)

lemma factor_eq (p : LogPair u T) (hD : 0 < D) (h : Safe B D (squares u) v)
    (hv : ‖v‖ < T) (χ : ℝ) (i) : factor χ u (squares u) v i = p.wave χ i v := by
  rw [factor,determined h hD (exactProd_reg p hv)
    (fun w hw => exactProd_fixed p (hw.trans_lt hv)),log_identify p hv,LogPair.wave]
  congr 2
  ring

end DiskFlow
end DelayedHopf
