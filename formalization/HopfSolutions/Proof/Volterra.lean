module

public import HopfSolutions.Proof.Segments
public import HopfSolutions.Proof.PlainModes

/-! A single integral operator independent of the contour chosen for each physical mode. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {a : Data} {b e η l : ℝ} {z d : ℂ} {j : ℤ} {f g : ℂ → ℂ}

lemma compact (ha : a.Valid) (hb : Apex a b) (e : ℝ) :
    IsCompact (wedge a b e) := by
  apply (isCompact_closedBall (0:ℂ) (a.T+b+a.q*(b+1))).of_isClosed_subset (wedge_closed ..)
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  have hx := wedge_time ha hb hz
  have hy := wedge_roof ha hb hz
  apply (Complex.norm_le_abs_re_add_abs_im z).trans
  apply add_le_add _ hy
  exact abs_le.mpr ⟨by linarith [hx.1,hb.pos],by linarith [hx.2,ha.T_pos]⟩

def K (a : Data) (η : ℝ) (j : ℤ) (z v : ℂ) :=
  Complex.exp (Initial.quad a η j z-Initial.quad a η j v)

def tiltIn (a : Data) (η : ℝ) (j : ℤ) (f : ℂ → ℂ) (v : ℂ) :=
  Complex.exp (-Initial.quad a η j v)*f v

def J (a : Data) (η : ℝ) (j : ℤ) (f : ℂ → ℂ) (z : ℂ) :=
  Complex.exp (Initial.quad a η j z)*primitive (-a.T) (tiltIn a η j f) z

lemma quad_diff (a : Data) (η : ℝ) (j : ℤ) :
    Differentiable ℂ (Initial.quad a η j) := by
  unfold Initial.quad Initial.arg
  fun_prop

lemma K_norm (ha : a.Valid) (η : ℝ) (j : ℤ) (z v : ℂ) :
    ‖K a η j z v‖ = weight a η (omega a η j) z v := by
  rw [K,Complex.norm_exp,Complex.sub_re,quadratic_re ha,quadratic_re ha,← sub_div]
  rfl

lemma K_join (a : Data) (η : ℝ) (j : ℤ) (z w v : ℂ) :
    K a η j z w * K a η j w v = K a η j z v := by
  rw [K,K,K,← Complex.exp_add,sub_add_sub_cancel]

lemma K_real (a : Data) (η : ℝ) (j : ℤ) (s t : ℝ) :
    K a η j s t = kernel a η j s t := by
  rw [K,Initial.quad_phase,Initial.quad_phase,phase,phase,← sub_div]
  rfl

@[simp] lemma J_zero (a : Data) (η : ℝ) (j : ℤ) (f : ℂ → ℂ) : J a η j f (-a.T) = 0 := by
  simp [J]

lemma tiltIn_approx {S : Set ℂ} (hs : IsCompact S) (hf : Approximable S f)
    (a : Data) (η : ℝ) (j : ℤ) : Approximable S (tiltIn a η j f) :=
  (Approximable.of_entire (quad_diff a η j).neg.cexp).mul hf hs

lemma J_approx (ha : a.Valid) (hb : Apex a b) (he : -a.T ≤ e)
    (hf : Approximable (wedge a b e) f) (η : ℝ) (j : ℤ) :
    Approximable (wedge a b e) (J a η j f) := by
  have hs := compact ha hb e
  exact (Approximable.of_entire (quad_diff a η j).cexp).mul
    (approx_primitive (tiltIn_approx hs hf a η j) hs (wedge_convex ..) (wedge_start ha hb he)) hs

lemma J_step (ha : a.Valid) (hb : Apex a b) (he : -a.T ≤ e)
    (hf : Approximable (wedge a b e) f) (hl : 0 ≤ l)
    (hw : ∀ t ∈ Icc 0 l, walk z d t ∈ wedge a b e) (η : ℝ) (j : ℤ) :
    J a η j f z = K a η j z (walk z d l)*J a η j f (walk z d l) +
      piece z d l (fun v => K a η j z v*f v) := by
  have hi := tiltIn_approx (compact ha hb e) hf a η j
  have hp := piece_primitive hi (wedge_convex ..) (wedge_start ha hb he) hl hw
  have hx : (fun v => K a η j z v*f v) =
      (fun v => Complex.exp (Initial.quad a η j z)*tiltIn a η j f v) := by
    ext1 v
    rw [K,sub_eq_add_neg,Complex.exp_add,tiltIn,mul_assoc]
  rw [hx,piece_mul,hp,J,J,← mul_assoc (K ..),K,← Complex.exp_add,sub_add_cancel]
  ring

lemma piece_norm {C : ℂ → ℝ} (hl : 0 ≤ l) (hc : Continuous C) (hd : ‖d‖ ≤ 2)
    (h : ∀ t ∈ Icc 0 l, ‖g (walk z d t)‖ ≤ C (walk z d t)) :
    ‖piece z d l g‖ ≤ 2 * ∫ t in (0:ℝ)..l, C (walk z d t) := by
  rw [piece,← intervalIntegral.integral_const_mul]
  have hh : Continuous (fun t => 2*C (walk z d t)) := by unfold walk; fun_prop
  refine intervalIntegral.norm_integral_le_of_norm_le hl
    (Eventually.of_forall fun t ht => ?_) (hh.intervalIntegrable ..)
  rw [norm_mul]
  exact mul_le_mul hd (h _ ⟨ht.1.le,ht.2⟩) (norm_nonneg _) zero_le_two

end Contour
end DelayedHopf
