module

public import HopfSolutions.Proof.Singularity
public import HopfSolutions.Proof.ClockExists
public import HopfSolutions.Proof.EntireApprox

/-! Positive product majorants up to a fixed distance before the first positive singularity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DiskFlow


open Carrier Slit

variable {u : State} {T r d D : ℝ}

lemma reciprocal {f g : ℝ → ℝ} (hd : 0 < D)
    (hh : ∀ t ∈ Icc r (r+D), HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc r (r+D), (f t)^2 ≤ g t) : f r ≤ D⁻¹ := by
  by_cases h : 0 < f r
  · have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r (r+D))
      (fun t ht => (hh t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hh t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => (sq_nonneg _).trans (hg t (interior_subset ht)))
    have hp (t) (ht : t ∈ Icc r (r+D)) : 0 < f t :=
      h.trans_le (hm ⟨le_rfl,by linarith⟩ ht ht.1)
    have hu (t) (ht : t ∈ Icc r (r+D)) :
        HasDerivAt (fun s => (f s)⁻¹ + s) (-g t/(f t)^2+1) t :=
      ((hh t ht).inv (hp t ht).ne').add (hasDerivAt_id' t)
    have hv := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc r (r+D))
      (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hu t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [neg_div,neg_add_eq_sub,sub_nonpos,le_div_iff₀ (sq_pos_of_pos (hp t ht')),one_mul]
        exact hg t ht')
    have he : r+D ∈ Icc r (r+D) := ⟨by linarith,le_rfl⟩
    have hw := hv ⟨le_rfl,he.1⟩ he he.1
    dsimp only at hw
    rw [← inv_inv (f r)]
    exact (inv_le_inv₀ (inv_pos.mpr h) hd).mpr (by linarith [inv_pos.mpr (hp _ he)])
  exact (le_of_not_gt h).trans (inv_nonneg.mpr hd.le)

def rise (R : Side → ℝ → ℝ) (i : Side) (t : ℝ) := 2*R i t*(R i t+2*R i.other t)

def output (p : LogPair u T) (i : Side) (t : ℝ) := (prodWave (p.wave 0) i t).re

lemma output_sq (p : LogPair u T) (i : Side) (t : ℝ) :
    output p i t = ‖p.wave 0 i t‖^2 := by
  simp [output,prodWave,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

lemma output_nonneg (p : LogPair u T) (i : Side) (t : ℝ) : 0 ≤ output p i t := by
  rw [output_sq]
  exact sq_nonneg _

lemma output_deriv (p : LogPair u T) (i : Side) (t : ℝ) (ht : t < T) :
    HasDerivAt (output p i) (rise (output p) i t) t := by
  have he (j : Side) : p.prod j t = (output p j t : ℂ) := by
    rw [← p.prod_wave 0 j (mem_left ht),output_sq]
    simp [prodWave,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hh := (p.prod_deriv 0 i (mem_left ht)).real_of_complex
  rw [he i,he i.other,← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Complex.ofReal_add,← Complex.ofReal_mul,Complex.ofReal_re] at hh
  exact hh


structure Major (u : State) (d D : ℝ) (R : Side → ℝ → ℝ) : Prop where
  init : ∀ i, R i 0 = ‖u i‖
  nonneg : ∀ i t, 0 ≤ R i t
  deriv : ∀ i t, t ≤ d → HasDerivAt (R i) (rise R i t) t
  bound : ∀ i t, t ≤ d → R i t ≤ D⁻¹

lemma major (u : State) (hD : 0 < D)
    (hm : (d+D)*Clock.speed ‖u .plus‖ ‖u .minus‖ < 1) :
    ∃ R, Major u d D R := by
  let v : State := fun i => Real.sqrt ‖u i‖
  have hv (i) : ‖v i‖ ^ 2 = ‖u i‖ := by
    rw [show v i = ((Real.sqrt ‖u i‖ : ℝ) : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,Real.sq_sqrt (norm_nonneg _)]
  by_cases hs : 0 < ‖u .plus‖ + ‖u .minus‖
  · let T := blowup ‖u .plus‖ ‖u .minus‖
    obtain ⟨p,_⟩ := constructed (u := v) (T := T) (by rwa [hv,hv]) (by rw [hv,hv])
    have ht : d+D < T := by
      change (d+D)*T⁻¹ < 1 at hm
      rwa [← div_eq_mul_inv,div_lt_iff₀ p.pos,one_mul] at hm
    refine ⟨output p,fun i => ?_,output_nonneg p,fun i t h =>
      output_deriv p i t (by linarith),fun i t h => ?_⟩
    · rw [output_sq,Complex.ofReal_zero,LogPair.wave_init,hv]
    · apply reciprocal hD (g := rise (output p) i)
      · exact fun z hz => output_deriv p i z (by linarith [hz.2])
      intro z _
      unfold rise
      nlinarith only [sq_nonneg (output p i z),
        mul_nonneg (output_nonneg p i z) (output_nonneg p i.other z)]
  refine ⟨fun _ _ => 0,?_,fun _ _ => le_rfl,?_,fun _ _ _ => inv_nonneg.mpr hD.le⟩
  · rintro (_|_) <;> linarith [norm_nonneg (u .plus),norm_nonneg (u .minus)]
  intro i t _
  simpa [rise] using (hasDerivAt_const t (0:ℝ))

namespace Major

variable {R : Side → ℝ → ℝ} (m : Major u d D R)

include m

lemma cont (i) : ContinuousOn (R i) (Iic d) :=
  fun t ht => (m.deriv i t ht).continuousAt.continuousWithinAt

lemma integral (i) (hr : r ∈ Icc 0 d) :
    R i r = ‖u i‖ + ∫ t in (0:ℝ)..1, r*rise R i (r*t) := by
  have ht (t : ℝ) (hh : t ∈ uIcc (0:ℝ) 1) : r*t ≤ d := by
    rw [uIcc_of_le zero_le_one] at hh
    exact (mul_le_of_le_one_right hr.1 hh.2).trans hr.2
  have hh (j) : ContinuousOn (fun t => R j (r*t)) (uIcc (0:ℝ) 1) :=
    (m.cont j).comp (by fun_prop) (fun t h => ht t h)
  have hd (t : ℝ) (h : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s => R i (r*s)) (r*rise R i (r*t)) t := by
    simpa only [mul_one,mul_comm] using!
      (m.deriv i _ (ht t h)).comp t ((hasDerivAt_id' t).const_mul r)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd,mul_one,mul_zero,m.init]
  · ring
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_const.mul ((continuousOn_const.mul (hh i)).mul
    ((hh i).add (continuousOn_const.mul (hh i.other))))

end Major

end DiskFlow
end DelayedHopf
