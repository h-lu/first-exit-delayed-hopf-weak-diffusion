module

public import HopfSolutions.Proof.RecenterForced

/-! A joint bound for the incoming error and the forcing at the highest degree. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Tracks Passage Spectral

variable {x y t s r a' b' c A B C D L M : ℝ} {I : Set ℝ} {f g ρ : ℝ → ℝ}
variable {u : ℝ → ℂ} {z v w : ℂ} {m k d : ℕ} {i : Channel} {n : ℤ}
variable {P Q H : ℕ → ℂ} {U V : ℝ → ℕ → ℂ} {u₀ v₀ w₀ : Jet}
variable {a : Data} {b : Setup} {η χ χ₀ : ℝ} {X : Space} {F : Frame}
variable {S : Set ℂ} {J W Z : ℂ → Jet} {T : Finset ℤ} {p : ℤ → ℝ}

open Growth
variable {ξ : ℂ}

structure Costs (a : Data) (b : Setup) (η : ℝ) (F : Frame) (S : Set ℂ)
    (W Z : ℂ → Jet) (A : ℝ) : Prop where
  initial : ∀ z ∈ wall a F.left F.right,
    Control (bigDegree b η) (F.rad b η F.left) freq (W z) A
  source : ∀ z ∈ S, Control (bigDegree b η) (F.rad b η z.re) freq (Z z) A

lemma cap_part (hr : 0 ≤ r) (L : ℝ) (hu : Control m r freq u₀ A) (T i) :
    part m r (cap L) T u₀ i ≤ A := by
  apply le_trans _ (hu i T)
  exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (cap_le L n) (pnorm_nn hr _ _)

namespace Forced
variable (h : Forced a b η χ χ₀ X ξ F S J W Z)
include h
lemma phase_nn : 0 ≤ χ₀ := (abs_nonneg _).trans h.phase

lemma sector (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 1 ≤ L) (ha : Costs a b η F S W Z A)
    (hb : Major b η χ₀ F S W L B) (hz : z ∈ S) (hv : Slope a v)
    (ht : ∀ n ∈ T, velocity a i n = v) :
    part (bigDegree b η) (F.rad b η z.re) (cap L) T (W z) i ≤
      (A+B/8)*Growth.factor χ₀ η F.left z.re := by
  let f := fun s => part (bigDegree b η) (F.rad b η s) (cap L) T (W (along z v s)) i
  let g := fun s => (A+B/8)*Growth.factor χ₀ η F.left s
  have hx := (h.back.sub hz).1
  have hg (t : ℝ) : HasDerivAt g (amp χ₀/η*g t) t := factor_d ..
  have h₀ : f F.left ≤ g F.left := by
    have hh := cap_part (h.room.radius_pos F (hx.trans (h.back.sub hz).2.1)).le L
      (ha.initial _ (foot hv (h.back.sub hz))) T i
    apply hh.trans
    simpa only [g,Growth.factor,sub_self,mul_zero,Real.exp_zero,mul_one] using
      (le_add_of_nonneg_right (by positivity : 0 ≤ B/8) : A ≤ _)
  have hf := h.part_cont hz hv (cap L) T i
  suffices f z.re ≤ g z.re by simpa [f,g] using this
  apply compare_le hf (fun t _ => (hg t).continuousAt.continuousWithinAt) h₀ hx (6/η)
  intro t hs _
  have hu := h.back.stays hz hv (Ioc_subset_Icc_self hs)
  have hp := h.phase_nn
  have he := h.room.ep
  have hw := h.tangent_part hu hL (hb _ hu) T i
  rw [hv.re] at hw
  have hh := h.part_support hz (Ioc_subset_Icc_self hs) ht (cap_one hL)
  have hk := mul_le_mul_of_nonneg_left hw (show 0 ≤ (4*(1+χ₀))/η by positivity)
  refine ⟨_,_,hh,(hg t).hasDerivWithinAt,?_⟩
  have hs' := cap_part (h.at_radius hu).le L (ha.source _ hu) T i
  rw [hv.re] at hs'
  have hv' : 1 ≤ Growth.factor χ₀ η F.left t :=
    Real.one_le_exp_iff.mpr (mul_nonneg (div_pos (amp_pos hp) he).le (sub_nonneg.mpr hs.1.le))
  have hf' : A ≤ (96*(1+χ₀))/η * (A*Growth.factor χ₀ η F.left t) :=
    (le_mul_of_one_le_right hA hv').trans (le_mul_of_one_le_left (mul_nonneg hA (Growth.factor_pos ..).le)
      (by rw [le_div_iff₀ he]; linarith only [hp,h.room.small.2]))
  unfold g amp
  simp only [div_eq_mul_inv] at hk hf' ⊢
  linarith only [hk,hs',hf']
end Forced


namespace Forced
variable (h : Forced a b η χ χ₀ X ξ F S J W Z)
include h
lemma improve (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 1 ≤ L) (ha : Costs a b η F S W Z A)
    (hb : Major b η χ₀ F S W L B) : Major b η χ₀ F S W L (2*A+B/4) := by
  intro z hz i T
  have h₁ := h.sector (i := i) (T := T.erase 0) hA hB hL ha hb hz (one_slope h.room.valid)
    (fun n hn => by simp [velocity,(Finset.mem_erase.mp hn).1])
  have h₂ := h.sector (i := i) (T := {0}) hA hB hL ha hb hz
    (velocity_slope h.room.valid i 0) (fun n hn => by rw [Finset.mem_singleton.mp hn])
  apply le_trans _ ((add_le_add h₁ h₂).trans_eq (by ring :
    (A+B/8)*Growth.factor χ₀ η F.left z.re + (A+B/8)*Growth.factor χ₀ η F.left z.re =
      (2*A+B/4)*Growth.factor χ₀ η F.left z.re))
  unfold part
  rw [Finset.sum_singleton]
  by_cases ht : (0:ℤ) ∈ T
  · rw [Finset.sum_erase_add _ _ ht]
    exact le_rfl
  rw [Finset.erase_eq_of_notMem ht]
  exact le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (cap_one hL 0))
    (pnorm_nn (h.at_radius hz).le _ _))

lemma major_exists (hL : 1 ≤ L) : ∃ M ≥ (0:ℝ), Major b η χ₀ F S W L M := by
  obtain ⟨D,hD,hd⟩ := h.var.bounded
  let m := bigDegree b η
  let R := max (F.rad b η F.left) 0
  let V := ∑ j ∈ Finset.range (m+1), R^j
  have hR : 0 ≤ R := le_max_right ..
  have hV : 0 ≤ V := Finset.sum_nonneg (fun _ _ => by positivity)
  have hl := zero_le_one.trans hL
  have hm := Cells.totalMass_pos
  have hn : 0 ≤ L*D*V*Cells.totalMass := by positivity
  refine ⟨_,hn,?_⟩
  intro z hz i T
  have hx := (h.back.sub hz).1
  have hr := h.at_radius hz
  have hu : F.rad b η z.re ≤ R := by
    have hh := rad_drop F b η h.room.spare hx
    exact (le_trans (le_add_of_nonneg_right (mul_nonneg (mul_pos h.room.Rpos h.room.ep).le
      (sub_nonneg.mpr hx))) hh).trans (le_max_left ..)
  apply le_trans _ (le_mul_of_one_le_right hn (Real.one_le_exp_iff.mpr
    (mul_nonneg (div_pos (amp_pos h.phase_nn) h.room.ep).le (sub_nonneg.mpr hx))))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Cells.sqTail_sum.sum_le_tsum T (fun _ _ => (Cells.sqTail_pos _).le)) (by positivity :
      0 ≤ L*D*V))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have ht := Cells.sqTail_pos n
  have hv : pnorm m (F.rad b η z.re) (W z i n) ≤ D*Cells.sqTail n*V := by
    apply (pnorm_mono _ _ hr.le hu).trans
    unfold V pnorm
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hd z hz i n j) (pow_nonneg hR _)
  exact (mul_le_mul (min_le_left L (freq n)) hv (pnorm_nn hr.le _ _) hl).trans_eq (by ring)
end Forced

namespace Forced
variable (h : Forced a b η χ χ₀ X ξ F S J W Z)
include h

lemma major_bound (hA : 0 ≤ A) (hL : 1 ≤ L) (ha : Costs a b η F S W Z A) :
    Major b η χ₀ F S W L (4*A) := by
  obtain ⟨M,hM,hm⟩ := h.major_exists hL
  have hi (d : ℕ) : Major b η χ₀ F S W L (4*A + (1/4)^d*M) := by
    induction d with
    | zero =>
      intro z hz i
      apply (hm z hz i).le
      exact mul_le_mul_of_nonneg_right (by simp [hA]) (Growth.factor_pos ..).le
    | succ d ih =>
      intro z hz i
      apply (h.improve hA (by positivity) hL ha ih z hz i).le
      exact mul_le_mul_of_nonneg_right (by rw [pow_succ]; linarith) (Growth.factor_pos ..).le
  intro z hz i T
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have hh := ((ht.mul_const M).const_add (4*A)).mul_const (Growth.factor χ₀ η F.left z.re)
  simp only [zero_mul,add_zero] at hh
  exact ge_of_tendsto hh (Eventually.of_forall (fun d => hi d z hz i T))

lemma full_control (hA : 0 ≤ A) (ha : Costs a b η F S W Z A) (hz : z ∈ S) :
    Control (bigDegree b η) (F.rad b η z.re) freq (W z) (4*A*Growth.factor χ₀ η F.left z.re) := by
  intro i T
  let L := 1+∑ n ∈ T, freq n
  have hp : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (freq_pos _).le)
  apply le_trans _ (h.major_bound hA hp ha z hz i T)
  apply Finset.sum_le_sum
  intro n hn
  have hq : freq n ≤ L := (Finset.single_le_sum (f := freq) (fun _ _ => (freq_pos _).le)
    hn).trans (le_add_of_nonneg_left zero_le_one)
  rw [Growth.cap,min_eq_right hq]

lemma propagate (hA : 0 ≤ A) (ha : Costs a b η F S W Z A) (hz : z ∈ S) :
    JetBound (bigDegree b η) (F.rad b η z.re) (8*A*Growth.factor χ₀ η F.left z.re) (W z) := by
  have hu := h.full_control hA ha hz
  apply from_finite (h.at_radius hz).le (h.short _ hz)
  intro T
  simp only [jet_eq,Finset.sum_add_distrib]
  exact (add_le_add (hu .direct T) (hu .reflected T)).trans_eq (by ring)
end Forced

end Sweep
end DelayedHopf

