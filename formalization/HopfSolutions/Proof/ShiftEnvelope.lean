module

public import HopfSolutions.Proof.ShiftDirection

/-! Uniform mixed comparison by iteration of the weighted estimate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Shift

open Tracks Spectral Passage Growth Dependence Recenter
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

variable {Y Z : ℝ → Jet} {T : ℝ} {π₀ : Channel → ℤ → ℂ}

open Fast
variable {G₁ : Fast.System} {k₁ : ℕ}
variable {ρ ν σ : ℝ} {E : ℝ → Jet} {u : ℝ → ℝ} {J₀ : Finset ℤ}

namespace Coupled
variable (h : Coupled G₁ m r T C M A ρ B Y Z E)
include h

lemma forward_estimate (hL : 0 ≤ L) (hz : Envelope m r T ρ L Z) (ht : t ∈ Icc 0 T)
    (i) (hJ : 0 ∉ J₀) :
    ∑ n ∈ J₀, pnorm m r (Z t i n) ≤ (B+L/8)*weight ρ t := by
  apply h.compare (u := fun s => s) (σ := 1) hL hz (Icc_subset_Icc_right ht.2)
    (fun s _ => (hasDerivAt_id' s).hasDerivWithinAt) ht.1 abs_one
  · intro n hn
    have hn' : n ≠ 0 := by rintro rfl; exact hJ hn
    linarith only [h.forward i n hn']
  simpa only [weight,mul_zero,Real.exp_zero,mul_one] using h.left i J₀ hJ

lemma backward_estimate (hL : 0 ≤ L) (hz : Envelope m r T ρ L Z) (ht : t ∈ Icc 0 T)
    (i) : pnorm m r (Z t i 0) ≤ (B+L/8)*weight ρ t := by
  have hm : MapsTo (fun s => T-s) (Icc 0 (T-t)) (Icc 0 T) := by
    intro s hs
    exact ⟨by linarith [hs.2,ht.1],sub_le_self _ hs.1⟩
  have hc (n) (hn : n ∈ ({0} : Finset ℤ)) :
      -1 * -(G₁.heat i n).re+C*freq n ≤ 2*ρ*(-1)-ρ := by
    rw [Finset.mem_singleton.mp hn]
    linarith only [h.backward i]
  have hb := h.compare hL hz hm
    (fun s _ => ((hasDerivAt_id' s).const_sub T).hasDerivWithinAt)
    (sub_nonneg.mpr ht.2) (by norm_num) hc (by simpa using h.right i)
  simpa using hb

lemma improve (hL : 0 ≤ L) (hz : Envelope m r T ρ L Z) :
    Envelope m r T ρ (2*B+L/4) Z := by
  intro t ht
  refine ⟨h.short ht,fun i S => ?_⟩
  have ha := h.forward_estimate hL hz ht i (Finset.notMem_erase 0 S)
  have hb := h.backward_estimate hL hz ht i
  apply le_trans _ ((add_le_add ha hb).trans_eq (by ring :
    (B+L/8)*weight ρ t + (B+L/8)*weight ρ t = (2*B+L/4)*weight ρ t))
  simp only [one_mul,line]
  by_cases hs : (0:ℤ) ∈ S
  · rw [Finset.sum_erase_add _ _ hs]
  rw [Finset.erase_eq_of_notMem hs]
  exact le_add_of_nonneg_right (pnorm_nn h.hr.le _ _)

lemma bound : Envelope m r T ρ (4*B) Z := by
  obtain ⟨D,hD,hd⟩ := h.size
  have hB := h.hb
  have hh (j : ℕ) : Envelope m r T ρ (4*B+(1/4)^j*D) Z := by
    induction j with
    | zero =>
      intro t ht
      apply (hd t ht).le
      exact (le_mul_of_one_le_right hD (weight_one h.hp ht.1)).trans
        (mul_le_mul_of_nonneg_right (by simp [hB]) (weight_pos ..).le)
    | succ j ih =>
      intro t ht
      apply (h.improve (by positivity) ih t ht).le
      exact mul_le_mul_of_nonneg_right (by rw [pow_succ]; linarith) (weight_pos ..).le
  intro t ht
  refine ⟨h.short ht,fun i S => ?_⟩
  have hv := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have he := ((hv.mul_const D).const_add (4*B)).mul_const (weight ρ t)
  simp only [zero_mul,add_zero] at he
  exact ge_of_tendsto he (Eventually.of_forall (fun j => (hh j t ht).bound i S))

lemma initial (hT : 0 ≤ T) : Mass m r (4*B) (Z 0) := by
  simpa only [weight,mul_zero,Real.exp_zero,mul_one] using h.bound _ (left_mem_Icc.mpr hT)

end Coupled

end Shift
end DelayedHopf
