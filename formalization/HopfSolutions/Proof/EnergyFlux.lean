module

public import HopfSolutions.Proof.LocalEnergy

/-! An exact flux identity with both parts of the complex diffusion retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DampingEnergy

open Heat


def Scaled (δ : ℝ) (u y : Profile) := SpaceDeriv u (δ⁻¹ • y)

variable {δ : ℝ} {u y z v d : Profile}

lemma Scaled.mk (hd : 0 < δ) (h : SpaceDeriv u y) : Scaled δ u (δ • y) := by
  rwa [Scaled,inv_smul_smul₀ hd.ne']

lemma space_scale (h : SpaceDeriv u y) (c : ℝ) : SpaceDeriv (c • u) (c • y) :=
  fun x => (h x).const_smul c

lemma Scaled.deriv (h : Scaled δ u y) (x t : ℝ) :
    HasDerivAt (shift x u) (δ⁻¹ • shift x y t) t := shift_der h x t

def flux (l : ℂ) (γ : ℝ) (u y v : ℂ) := dot u (l*y) + γ*dot y v

def net (l : ℂ) (γ q : ℝ) (u y z v d : ℂ) :=
  action γ u y v d - production l γ q u y z (v-l*z)

lemma net_eq (l : ℂ) (γ q : ℝ) (u y z v d : ℂ) :
    net l γ q u y z v d = q * flux l γ u y v +
      dot u (l*z) + dot y (l*y) + γ*(dot y d + dot z v) := by
  rw [net,production,add_sub_cancel]
  unfold action flux dot
  rw [inner_sub_right]
  ring

lemma net_cont (l : ℂ) (γ δ x : ℝ) (u y z v d : Profile) :
    Continuous fun t => weight δ t *
      net l γ (bias δ t) (shift x u t) (shift x y t) (shift x z t) (shift x v t)
        (shift x d t) := by
  simp_rw [net_eq,flux,dot]
  fun_prop

lemma flux_der (hd : 0 < δ) (hu : Scaled δ u y) (hy : Scaled δ y z) (hv : Scaled δ v d)
    (l : ℂ) (γ x t : ℝ) :
    HasDerivAt (fun t => δ * (weight δ t * flux l γ (shift x u t) (shift x y t) (shift x v t)))
      (weight δ t *
        net l γ (bias δ t) (shift x u t) (shift x y t) (shift x z t) (shift x v t)
          (shift x d t)) t := by
  have h1 := (hu.deriv x t).inner ℝ ((hy.deriv x t).const_mul l)
  have h2 := (hy.deriv x t).inner ℝ (hv.deriv x t)
  convert ((weight_der δ t).mul (h1.add (h2.const_mul γ))).const_mul δ using 1
  · rfl
  rw [net_eq]
  unfold flux dot
  simp only [Pi.add_apply,mul_smul_comm,real_inner_smul_left,real_inner_smul_right]
  field_simp
  <;> ring

lemma net_zero (hd : 0 < δ) (hu : Scaled δ u y) (hy : Scaled δ y z) (hv : Scaled δ v d)
    (l : ℂ) (γ x : ℝ) :
    (∫ t in (0:ℝ)..period, weight δ t *
      net l γ (bias δ t) (shift x u t) (shift x y t) (shift x z t) (shift x v t)
        (shift x d t)) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => flux_der hd hu hy hv l γ x t) ((net_cont _ _ _ _ _ _ _ _ _).intervalIntegrable _ _),
    weight_period,shift_period,shift_period,shift_period,sub_self]


lemma rate_le (hd : 0 < δ) (hu : Scaled δ u y) (hy : Scaled δ y z) (hv : Scaled δ v d)
    {l : ℂ} {γ C : ℝ} (hc : 0 < C) (x : ℝ)
    (h : ∀ t, production l γ (bias δ t) (shift x u t) (shift x y t) (shift x z t)
        (shift x v t - l*shift x z t) ≤ C - density γ (shift x u t) (shift x y t)) :
    changeRate δ x γ u y v d ≤ 2*δ*C - level δ x γ u y := by
  let G t := weight δ t * net l γ (bias δ t) (shift x u t) (shift x y t)
    (shift x z t) (shift x v t) (shift x d t)
  let A t := weight δ t * action γ (shift x u t) (shift x y t) (shift x v t) (shift x d t)
  let H t := weight δ t * density γ (shift x u t) (shift x y t)
  have hg : IntervalIntegrable G volume 0 period :=
    (net_cont l γ δ x u y z v d).intervalIntegrable _ _
  have ha : IntervalIntegrable A volume 0 period := (change_cont δ x γ u y v d).intervalIntegrable _ _
  have hh : IntervalIntegrable H volume 0 period := (level_cont δ x γ u y).intervalIntegrable _ _
  have hw := (weight_cont δ).intervalIntegrable 0 period (μ := volume)
  have ht : (∫ t in (0:ℝ)..period, A t) ≤
      ∫ t in (0:ℝ)..period, G t + (weight δ t*C - H t) := by
    apply intervalIntegral.integral_mono_on period_pos.le ha (hg.add ((hw.mul_const C).sub hh))
    intro t _
    unfold G A H net
    linarith [mul_le_mul_of_nonneg_left (h t) (weight_pos δ t).le]
  have he : (∫ t in (0:ℝ)..period, G t) = 0 := net_zero hd hu hy hv l γ x
  rw [intervalIntegral.integral_add hg ((hw.mul_const C).sub hh),
    intervalIntegral.integral_sub (hw.mul_const C) hh,he,zero_add,
    intervalIntegral.integral_mul_const] at ht
  rw [change_eq,level_eq]
  exact ht.trans (sub_le_sub (mul_le_mul_of_nonneg_right (total hd) hc.le) le_rfl)

end DampingEnergy
end DelayedHopf
