module

public import HopfSolutions.Proof.OuterChain

/-! Identification of one translated increment on any closed disk contained in the slit. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Outer

open DiskFlow Slit Carrier Taylor

variable {a : Data} {η χ χ₀ r R K B C D T δ ε s : ℝ} {t z w v : ℂ}
variable {i : Channel} {j : Side} {X : Space} {A : Waves} {W : Space → Factors}
variable {u b : State} {n k : ℕ}

def trajectory (p : LogPair u T) (z w : ℂ) : State := fun j => p.prod j (z+w)

lemma time_deriv (p : LogPair u T) (h : z+w ∈ slit T) (j : Side) :
    HasDerivAt (fun v => trajectory p z v j) (DiskFlow.rhs (trajectory p z w) j) w := by
  have hd := (p.prod_deriv 0 j h).congr_of_eventuallyEq
    (show p.prod j =ᶠ[𝓝 (z+w)] prodWave (p.wave 0) j from by
      filter_upwards [(open_slit T).mem_nhds h] with v hv using (p.prod_wave 0 j hv).symm)
  simpa only [Function.comp_def,trajectory,DiskFlow.rhs,mix,mul_one] using
    hd.comp w ((hasDerivAt_id' w).const_add z)

def Within (T : ℝ) (z : ℂ) (r : ℝ) := ∀ w : ℂ, ‖w‖ ≤ r → z+w ∈ slit T

lemma Within.reg (h : Within T z r) (p : LogPair u T) :
    DiskFlow.Regular r (trajectory p z) := by
  intro j w hw
  rw [Metric.mem_closedBall,dist_zero_right] at hw
  exact (time_deriv p (h w hw) j).continuousAt.continuousWithinAt

lemma Within.origin (h : Within T z r) (hr : 0 ≤ r) : z ∈ slit T := by
  simpa using h 0 (by simpa using hr)

lemma shift_fixed (p : LogPair u T) (h : Within T z ‖v‖) (j : Side) :
    step (fun i => p.prod i z) (trajectory p z) v j = trajectory p z v j := by
  have hh := ray_ftc (v := v)
    (fun w hw => time_deriv p (h w hw) j)
    (integrable (h.reg p) le_rfl j)
  have h0 : trajectory p z 0 j = p.prod j z := by simp [trajectory]
  rw [step,hh,h0,add_sub_cancel]

lemma advance (p : LogPair u T) (h : Within T z ‖v‖)
    (hb : b = fun i => p.prod i z) (hD : 0 < D) (hs : Safe B D b v) (j : Side) :
    integral b v j = (p.ell j (z+v)-p.ell j z)/2 ∧
    b j * Complex.exp (2*integral b v j) = p.prod j (z+v) := by
  subst b
  have he (w : ℂ) (hw : ‖w‖ ≤ ‖v‖) := shift_fixed (v := w) p
    (z := z) (fun y hy => h _ (hy.trans hw))
  have hd (w : ℂ) (hw : ‖w‖ ≤ ‖v‖) :
      HasDerivAt (fun y => p.ell j (z+y)/2) (mix (trajectory p z w) j) w := by
    convert ((p.deriv j (z+w) (h _ hw)).comp w
      ((hasDerivAt_id' w).const_add z)).div_const 2 using 1
    · rfl
    unfold mix trajectory
    ring
  have hw := ray_ftc hd (act_integrable (h.reg p) le_rfl j)
  rw [determined hs hD (h.reg p) he,action,hw,add_zero,← sub_div]
  refine ⟨rfl,?_⟩
  dsimp only
  rw [← p.exp_eq _ _ (h.origin (norm_nonneg _)),← p.exp_eq _ _ (h _ le_rfl),
    mul_assoc,← Complex.exp_add]
  congr 2
  ring


lemma chain (p : LogPair u T) (hs : ∀ l < k, Within T (l*v) ‖v‖) (hD : 0 < D)
    (hg : Good (squares u) v D k) :
    input (squares u) v k = (fun i => p.prod i (k*v)) ∧
    ∀ i, sum (squares u) v k i = (p.ell i (k*v)-p.ell i 0)/2 := by
  induction k with
  | zero => simp [input_zero,sum,p.init]; rfl
  | succ k ih =>
    obtain ⟨hi,hh⟩ := ih (fun l hl => hs l (Nat.lt_succ_of_lt hl)) (hg.short k.le_succ)
    have hm := advance p (hs k k.lt_succ_self) hi hD (hg.safe k.lt_succ_self le_rfl)
    rw [Nat.cast_succ,add_mul,one_mul]
    constructor
    · funext i
      rw [input_succ]
      exact (hm i).2
    intro i
    have hsum := hh i
    dsimp only [sum] at hsum ⊢
    rw [Finset.sum_range_succ,Pi.add_apply,hsum,(hm i).1]
    ring

end Outer
end DelayedHopf
