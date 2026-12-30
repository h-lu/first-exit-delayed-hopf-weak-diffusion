module

public import HopfSolutions.Proof.LogPair
public import HopfSolutions.Proof.MixedClock

/-! The endpoint limit and the rational factors for a single carrier and for equal masses. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Slit

open Carrier

variable {P Q T b : ℝ} {v : ℂ}

lemma blowup_comm (P Q : ℝ) : blowup P Q = blowup Q P := by
  change (∫ x in (0:ℝ)..1, Clock.kernel P Q x) / 2 =
    (∫ x in (0:ℝ)..1, Clock.kernel Q P x) / 2
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Clock.kernel, Clock.rad]
  ring_nf

lemma one_clock (hp : 0 < P) : blowup P 0 = 1 / (2*P) := by
  have h : (∫ x in (0:ℝ)..1, Clock.kernel P 0 x) = ∫ _x in (0:ℝ)..1, 1/P := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x hx
    rw [uIoc_of_le zero_le_one] at hx
    have hs := Real.sqrt_pos.mpr hx.1
    simp only [Clock.kernel,Clock.rad,sub_zero,mul_zero,add_zero,
      Real.sqrt_mul (sq_nonneg P),Real.sqrt_sq hp.le]
    field_simp
  change (∫ x in (0:ℝ)..1, Clock.kernel P 0 x)/2 = _
  rw [h,intervalIntegral.integral_const,sub_zero,one_smul]
  ring

lemma equal_clock (hp : 0 < P) : blowup P P = 1 / (6*P) := by
  have e : Clock.kernel P P = fun x => Real.sqrt x / (2*P) := by
    funext x
    simp only [Clock.kernel,Clock.rad,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_mul,zero_add,show 4*P*P = (2*P)^2 by ring,Real.sqrt_sq (by positivity : 0 ≤ 2*P)]
  change (∫ x in (0:ℝ)..1, Clock.kernel P P x)/2 = _
  rw [e,intervalIntegral.integral_div,Clock.sqrt_integral]
  ring

lemma tip {f g : ℝ → ℂ} {c : ℂ} (hc : c ≠ 0) (hg : Tendsto g (𝓝[<] T) (𝓝 0))
    (hm : Tendsto (fun x => f x * g x) (𝓝[<] T) (𝓝 c)) :
    Tendsto (fun x => ‖f x‖) (𝓝[<] T) atTop := by
  have he := hm.eventually (isOpen_ne_fun continuous_id (continuous_const (y := (0:ℂ))) |>.mem_nhds
    (show c ∈ {x : ℂ | x ≠ 0} from hc))
  have hi : Tendsto (fun x => (f x)⁻¹) (𝓝[<] T) (𝓝 0) := by
    have h := hg.div hm hc
    rw [zero_div] at h
    apply h.congr'
    filter_upwards [he] with x hx
    have hn : f x * g x ≠ 0 := hx
    have hf := left_ne_zero_of_mul hn
    have hg' := right_ne_zero_of_mul hn
    simp only [Pi.div_apply]
    field_simp
  have ht : Tendsto (fun x => ‖(f x)⁻¹‖) (𝓝[<] T) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using hi.norm, ?_⟩
    filter_upwards [he] with x hx
    exact norm_pos_iff.mpr (inv_ne_zero (left_ne_zero_of_mul (show f x * g x ≠ 0 from hx)))
  simpa [Pi.inv_def] using ht.inv_tendsto_nhdsGT_zero

lemma diff_lim (T : ℝ) : Tendsto (fun x : ℝ => (T:ℂ) - x) (𝓝[<] T) (𝓝 0) := by
  simpa using ((Complex.continuous_ofReal.continuousWithinAt
    (x := T) (s := Iio T)).tendsto.const_sub (T:ℂ))

def ell (b T : ℝ) (v : ℂ) := -(Real.log b:ℂ) - Complex.log (T - v)
def pole (b T : ℝ) (v : ℂ) := 1 / (b * (T - v))

lemma ell_exp (hb : 0 < b) (hv : v ∈ slit T) :
    Complex.exp (ell b T v) = pole b T v := by
  rw [ell,Complex.exp_sub,Complex.exp_neg,← Complex.ofReal_exp,Real.exp_log hb,
    Complex.exp_log (Complex.slitPlane_ne_zero (diff_mem hv)),pole,← div_div,one_div]

lemma ell_conj (b : ℝ) (hv : v ∈ slit T) : ell b T (conj v) = conj (ell b T v) := by
  rw [ell,ell,map_sub,map_neg,Complex.conj_ofReal,
    ← Complex.log_conj _ (Complex.slitPlane_arg_ne_pi (diff_mem hv)),map_sub,Complex.conj_ofReal]

lemma ell_deriv (b : ℝ) (hv : v ∈ slit T) :
    HasDerivAt (ell b T) (1 / ((T:ℂ)-v)) v := by
  convert ((((hasDerivAt_id' v).const_sub (T:ℂ)).clog (diff_mem hv)).const_sub
    (-(Real.log b:ℂ))) using 1
  · rfl
  ring

lemma pole_init (hb : 0 < b) (hp : 0 < P) (h : T = 1/(b*P)) : pole b T 0 = P := by
  rw [pole,h,sub_zero]
  push_cast
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hp' : (P:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

lemma pole_limit (hb : 0 < b) {k : ℂ} (hk : k ≠ 0) (T : ℝ) :
    Tendsto (fun x : ℝ => ‖k * pole b T x‖) (𝓝[<] T) atTop := by
  apply tip (f := fun x => k * pole b T x) hk
    (g := fun x => (b:ℂ)*(T-x)) (by simpa using (diff_lim T).const_mul (b:ℂ))
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hd := Complex.slitPlane_ne_zero (diff_mem (mem_left hx))
  dsimp [pole]
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp

variable {u : State}

def equalPair (hp : 0 < P) (he : ∀ i, ‖u i‖^2 = P) (ht : T = blowup P P) :
    LogPair u T where
  pos := by rw [ht,equal_clock hp]; positivity
  weight _ := 1
  ell _ := ell 6 T
  prod _ := pole 6 T
  exp_eq := fun _ _ hv => by rw [one_mul,ell_exp (by norm_num) hv]
  init i := by rw [pole_init (by norm_num) hp (ht.trans (equal_clock hp)),← he i,Complex.ofReal_pow]
  reflect _ _ hv := ell_conj _ hv
  deriv _ v hv := by
    convert ell_deriv 6 hv using 1
    unfold pole
    push_cast
    simp only [← div_div]
    ring
  blows := by simpa only [two_mul] using
    (pole_limit (b := 6) (by norm_num) (k := 2) (by norm_num) T)

def singlePair (hp : 0 < P) (he : ‖u .plus‖^2 = P) (hz : ‖u .minus‖^2 = 0)
    (ht : T = blowup P 0) : LogPair u T where
  pos := by rw [ht,one_clock hp]; positivity
  weight
    | .plus => 1
    | .minus => 0
  ell
    | .plus => ell 2 T
    | .minus => fun v => 2 * ell 2 T v
  prod
    | .plus => pole 2 T
    | .minus => fun _ => 0
  exp_eq i v hv := by cases i <;> simp [ell_exp (show (0:ℝ) < 2 by norm_num) hv]
  init i := by
    cases i <;> dsimp only
    · rw [pole_init (by norm_num) hp (ht.trans (one_clock hp)),← he,Complex.ofReal_pow]
    · exact_mod_cast hz.symm
  reflect i v hv := by cases i <;> simp [ell_conj _ hv,map_ofNat]
  deriv i v hv := by
    cases i
    · convert ell_deriv 2 hv using 1
      simp only [Side.other,pole,Complex.ofReal_ofNat,mul_zero,add_zero,← div_div]
      ring
    · convert (ell_deriv 2 hv).const_mul (2:ℂ) using 1
      simp only [Side.other,pole,Complex.ofReal_ofNat,zero_add,← div_div]
      ring
  blows := by simpa only [add_zero,one_mul] using
    (pole_limit (b := 2) (by norm_num) (k := 1) one_ne_zero T)

end Slit
end DelayedHopf
