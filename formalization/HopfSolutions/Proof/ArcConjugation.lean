module

public import HopfSolutions.Proof.ArcReflection

/-! Reflection of response values on the extended real diffusion arc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


open EvenFlow
variable {w h k z : ℂ} {A C U V : Spectrum} {p : ℝ}

lemma volKernel_star (A C : Spectrum) (b : ℂ) (hb : conj b = b) :
    volKernel (star A) (star C) b = star (volKernel A C b) := by
  funext x n
  simp only [volKernel,double_star,Pi.star_apply,Complex.star_def,map_div₀,hb]

lemma vol_star (K : ℝ → ℤ → ℂ) (U : Spectrum) (x : ℝ) (n : ℤ) :
    vol (star K) (star U) x n = conj (vol K U x n) := by
  rw [vol,vol,← conj_integral]
  simp only [Pi.star_apply,lp.coeFn_star,conj_conv,Complex.star_def]

lemma even_conj (s : EvenSystem w h k A C U V) :
    EvenSystem (conj w) (conj h) (conj k) (star A) (star C) (star U) (star V) := by
  obtain ⟨hu,hv,hk,hp,he⟩ := s
  have hd := volKernel_star A C 3 (Complex.conj_ofNat _)
  have hb := volKernel_star A A 6 (Complex.conj_ofNat _)
  have hf := volKernel_star C C 6 (Complex.conj_ofNat _)
  refine ⟨hu.star,hv.star,fun x hx => ?_,fun x hx n hn => ?_,fun x hx n hn => ?_⟩
  · obtain ⟨ha,hb',hc⟩ := hk x hx
    rw [hd,hb,hf]
    exact ⟨ha.star,hb'.star,hc.star⟩
  · obtain ⟨ha,hb'⟩ := hp x hx n hn
    simp only [star_mode,ha,hb',map_zero,and_self]
  obtain ⟨h₁,h₂⟩ := he x hx n hn
  rw [hd,hb,hf]
  simpa only [star_mode,vol_star,Pi.star_apply,lp.star_apply,Complex.star_def,Complex.conj_ofReal,
    map_mul,map_add,map_sub,symbol_conj] using And.intro (congrArg (conj : ℂ → ℂ) h₁)
      (congrArg (conj : ℂ → ℂ) h₂)

lemma response_conj (s : Response w h k z) : Response (conj w) (conj h) (conj k) (conj z) := by
  obtain ⟨A,C,U,V,ho,he,ht⟩ := s
  refine ⟨_,_,_,_,odd_conj ho,even_conj he,?_⟩
  simpa only [Function.comp_def,star_mode,map_mul,Complex.conj_ofReal] using
    (Complex.continuous_conj.tendsto z).comp ht

lemma limit_conj (hp : |p| ≤ 1) (h k : ℂ) :
    Limit (conj h) (conj k) (arc (-p)) = conj (Limit h k (arc p)) := by
  have he := response_conj (response (arc_zone hp) (arc_norm p) h k)
  rw [← arc_conj] at he
  exact ((response_iff (arc_zone (show |-p| ≤ 1 by rwa [abs_neg])) (arc_norm (-p))).mp he).symm

end Arc
end DelayedHopf
