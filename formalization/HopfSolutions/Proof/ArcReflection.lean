module

public import HopfSolutions.Proof.ArcSolutions

/-! Conjugation of the exact normalized inverse equations, including the strong high-mode remainder. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


open Wiener
variable {w b : ℂ} {A C : Spectrum}

lemma conj_integral (a b : ℝ) (f : ℝ → ℂ) :
    (∫ t in a..b, conj (f t)) = conj (∫ t in a..b, f t) := by
  rw [intervalIntegral,intervalIntegral,integral_conj,integral_conj,map_sub]

lemma conj_conv (u v : ℤ → ℂ) :
    conv (star u) (star v) = star (conv u v) := by
  funext n
  rw [conv_fiber,Pi.star_apply,conv_fiber,tsum_star]
  apply tsum_congr
  intro p
  rw [Pi.star_apply,Pi.star_apply,Complex.star_def,map_mul]

lemma star_mode (U : Spectrum) (x : ℝ) (n : ℤ) : (star U) x n = conj (U x n) := rfl

lemma triple_star (A C : Spectrum) (x : ℝ) (n : ℤ) :
    triple (star A) (star C) x n = conj (triple A C x n) := by
  simp only [triple,Pi.star_apply,lp.coeFn_star,conj_conv]
  rw [← conj_integral]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← conj_integral]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [Complex.star_def,map_div₀,Complex.conj_ofReal]

lemma double_star (A C : Spectrum) (x : ℝ) (n : ℤ) :
    double (star A) (star C) x n = conj (double A C x n) := by
  rw [double,double,← conj_integral]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Pi.star_apply,lp.coeFn_star,conj_conv,Complex.star_def,map_div₀,Complex.conj_ofReal]

lemma symbol_conj (n : ℤ) : conj (symbol n) = symbol n := by simp [symbol]

lemma start_conj (w b : ℂ) (x : ℝ) (n : ℤ) :
    oddStart (conj w) (conj b) x n = conj (oddStart w b x n) := by
  unfold oddStart
  split_ifs <;> simp [Complex.conj_ofNat]

lemma origin_conj (h : OddOrigin w b A) : OddOrigin (conj w) (conj b) (star A) := by
  obtain ⟨hz,K,hK,hh⟩ := h
  refine ⟨fun n => ?_,K,hK,?_⟩
  · rw [star_mode,hz]
    split <;> simp
  simpa only [star_mode,start_conj,← map_sub,RCLike.norm_conj] using hh

lemma odd_conj (h : OddSystem w A C) : OddSystem (conj w) (star A) (star C) := by
  obtain ⟨ha,hc,oa,oc,hp,he⟩ := h
  refine ⟨ha.star,hc.star,by simpa only [map_one] using origin_conj oa,origin_conj oc,
    fun x hx n hn => ?_,fun x hx n hn => ?_⟩
  · obtain ⟨h₁,h₂⟩ := hp x hx n hn
    simp only [star_mode,h₁,h₂,map_zero,and_self]
  obtain ⟨h₁,h₂⟩ := he x hx n hn
  rw [star_mode,star_mode,h₁,h₂,triple_star,triple_star]
  simp only [map_mul,map_sub,map_div₀,Complex.conj_ofNat,Complex.conj_ofReal,symbol_conj,and_self]

end Arc
end DelayedHopf
