module

public import HopfSolutions.Proof.EarlySolve
public import HopfSolutions.Proof.Prefix

/-! Restriction of the complex Volterra equation to the physical line, with the exact source and cubic coefficient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Iteration


open Contour
variable {a : Data} {η b e K M s : ℝ} {w : ℤ → ℝ} {u : Trace} {β : ℂ}

lemma real_mem (ha : a.Valid) (hb : Apex a b) (he : e ≤ b) (hs : s ∈ Icc (-a.T) e) :
    (s:ℂ) ∈ wedge a b e := by
  simp only [wedge,mem_ofPred_eq,Complex.ofReal_re,Complex.ofReal_im,abs_zero]
  exact ⟨hs.2,mul_nonneg (hb.left ha).le (by linarith [hs.1]),
    mul_nonneg (q_pos ha).le (sub_nonneg.mpr (hs.2.trans he))⟩

lemma integral_real (ha : a.Valid) (hb : Apex a b) (he : e ≤ b)
    {g : ℂ → ℂ} (hg : Approximable (wedge a b e) g)
    (hs : s ∈ Icc (-a.T) e) (η : ℝ) (j : ℤ) :
    J a η j g s = ∫ t in (-a.T)..s, kernel a η j s t*g t := by
  have hl : 0 ≤ s+a.T := by linarith [hs.1]
  have hx (t : ℝ) : walk (s:ℂ) 1 t = ((s-t:ℝ):ℂ) := by simp [walk]
  have hw (t : ℝ) (ht : t ∈ Icc 0 (s+a.T)) : walk (s:ℂ) 1 t ∈ wedge a b e := by
    rw [hx]
    exact real_mem ha hb he ⟨by linarith [ht.2],by linarith [ht.1,hs.2]⟩
  have h := J_step ha hb (hs.1.trans hs.2) hg hl hw η j
  rw [h,hx,show s-(s+a.T) = -a.T by ring,Complex.ofReal_neg,J_zero,mul_zero,
    zero_add,piece]
  simp only [hx,one_mul,K_real]
  simpa only [sub_zero,show s-(s+a.T) = -a.T by ring] using
    (intervalIntegral.integral_comp_sub_left (a := 0) (b := s+a.T)
      (fun t : ℝ => kernel a η j s t*g t) s)

def physical (u : Trace) : Trajectory := fun t => synth (u t)

lemma Bound.series {S : Set ℂ} {z : ℂ} (h : Bound S w M u)
    (hw : Cells.Cover w K) (hz : z ∈ S) : Summable (u z) :=
  (hw.sum.mul_left M).of_norm_bounded (h z hz)

lemma physical_cubic (hs : Summable (u s)) :
    fourierCoeff (cubicProfile (physical u s)) = Cells.react u s := by
  have h := synth_coeff hs
  change fourierCoeff (physical u s) = u s at h
  have ht : fourierCoeff (star (physical u s) : Profile) = refl u s := by
    ext1 n
    refine (Wiener.coeff_star (physical u s) n).trans ?_
    rw [h,refl,Complex.conj_ofReal]
  have h₁ : Summable (fourierCoeff (physical u s)) := h.symm ▸ hs
  have h₂ : Summable (fourierCoeff (star (physical u s) : Profile)) := by
    rw [ht]
    have hi := (hs.comp_injective (neg_injective (G := ℤ))).norm
    exact hi.of_norm_bounded (fun j => by simp [refl])
  have h₃ : Summable (fourierCoeff (physical u s * star (physical u s))) := by
    rw [Wiener.coeff_mul (u := physical u s) (v := star (physical u s)) h₁ h₂]
    exact Wiener.conv_summable (f := fourierCoeff (physical u s)) (g := fourierCoeff (star (physical u s) : Profile)) h₁ h₂
  rw [Wiener.cubic_eq,Wiener.coeff_mul (u := physical u s * star (physical u s)) (v := physical u s) h₃ h₁,
    Wiener.coeff_mul (u := physical u s) (v := star (physical u s)) h₁ h₂,h,ht]
  rfl

lemma Controlled.cont (ha : a.Valid) (hb : Apex a b) (he : e ≤ b)
    (hw : Cells.Cover w K) (hu : Controlled (wedge a b e) w M u) :
    ContinuousOn (physical u) (Icc (-a.T) e) := by
  refine synth_cont (f := fun t => u t) (fun j => ?_) (hw.sum.mul_left M)
    (fun j s hs => hu.2 _ (real_mem ha hb he hs) j)
  exact (hu.1 j).continuousOn.comp Complex.continuous_ofReal.continuousOn
    (fun _ => real_mem ha hb he)

end Iteration
end DelayedHopf
