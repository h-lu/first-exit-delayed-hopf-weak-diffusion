module

public import HopfSolutions.Proof.OscNear
public import HopfSolutions.Proof.WideSelection

/-! Simultaneous variation estimates with the order and disks of the chosen setup. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Oscillation

open Tracks Spectral Passage Growth Dependence Shift
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j l₀ : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

open Metric
variable {ρ ν θ h G₁ τ : ℝ}

theorem uniform (p : Transfer.Basis a b χ₀ B) (hw : Recenter.Wide a b)
    (hc : δ ≤ χ₀) {Λ : Covers} {V₀ : Variations}
    (ho : OrderWith a b δ d Λ) (hv : VariationLaw a b δ V₀)
    (hq : SignalBounds a b δ d) : TwoScales a b δ d Λ V₀ := by
  obtain ⟨D,_,hD⟩ := p.selection.scales
  obtain ⟨r,K,hr,hK,ht⟩ := atlas ho
  obtain ⟨k,_,hk,_,hm⟩ := hq
  let d₀ := p.selection.d
  have ha := p.valid
  have hp := d₀.positive
  have hχ₀ := p.q.phase
  have hb := p.q.cfg.pos
  have hf := p.selection.fit.uniform hb
  have hn := named (p.q.prepared_at hc)
  have hh := agreement hv
  have hs := Shift.ranges ha p.q.pos hD (Recenter.ready ha hχ₀.le hw p.selection.fit)
  have hr' := Fast.sqrt_zero.eventually_le_const hr
  have hp' := Fast.sqrt_zero.eventually_le_const (show 0 < d₀.s/8 by positivity)
  let w := 5*Shift.lip a (Fast.cubicCost χ₀)
  let z := Sweep.projectCost d₀ b + Sweep.mixCost d₀ b D
  have hM := Fast.cubic_pos hχ₀.le
  have he := Shift.remainder_rapid ha p.setup.2.2.2.2.1 hb hM.le
    (show 0 ≤ 4/d₀.s by positivity)
  have hK' := cost_pos d hK
  constructor
  · intro c₀
    let C₀ := max 0 c₀
    have hc₀ : 0 ≤ C₀ := le_max_left ..
    obtain ⟨H,R,hH,_,hg⟩ := geometry (b := b) ha p.q.lattice hc₀
    let c := stepCost d w (slopeCost C₀ H d₀.s)
    let M := cost d K*Real.exp (a.p*increment C₀ H)
    have hw' : 0 < w := mul_pos (by norm_num) (Shift.lip_pos a hM.le)
    have hc' : 0 < c := stepCost_pos d hw'.le (slopeCost_pos hc₀ hH hp).le
    have hM' : 0 < M := mul_pos hK' (Real.exp_pos _)
    have hl := room (mul_pos (Real.exp_pos (-b.Kstar)) hk) c z he d
    refine ⟨2*factor c M,mul_pos (by norm_num) (factor_pos hc'.le hM'.le),?_⟩
    filter_upwards [hf,hn,hh,hs,hr',hp',hl,hg,ht,hm]
      with η h₁ h₂ h₃ q h₄ h₅ h₆ geo h₇ h₈ χ hχ u hu X hx
    have hx' := Clock.sublevel_mono a η (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show c₀ ≤ C₀ from le_max_right ..) geo.small.1.le)
      geo.log_pos.le) hx
    obtain ⟨A₀,W₀,v,_,_,_,h⟩ := h₁ χ (hχ.trans hc) u hu
    obtain ⟨e⟩ := h X (Clock.sublevel_mono a η geo.inner hx')
    have hm' := (h₈ _ hχ _ hu).2
    exact near e geo q (h₂ _ hχ _ hu) hχ₀ (h₃ _ hχ _ hu) (h₇ _ hχ _ hu)
      h₄ h₅ hx' hm'.1 hk hm'.2.1 h₆
  · let c := stepCost d w (4/d₀.s)
    have hl := room (inv_pos.mpr hK) c z he d
    refine ⟨min K⁻¹ (cost d K)⁻¹,max (2*factor c (cost d K)) (cost d K),
      lt_min (inv_pos.mpr hK) (inv_pos.mpr hK'),lt_max_of_lt_right hK',?_⟩
    filter_upwards [hf,hn,hh,hs,hr',hp',hl,ht] with η h₁ h₂ h₃ q h₄ h₅ h₆ h₇
      χ hχ u hu D₁ x hx hxo y hy hz
    obtain ⟨A₀,W₀,v,_,_,_,h⟩ := h₁ χ (hχ.trans hc) u hu
    obtain ⟨e⟩ := h _ hx
    have he' := Fast.eta_sqrt q.scale.env.small
    exact away_real e q (h₂ _ hχ _ hu) hχ₀ (h₃ _ hχ _ hu) (h₇ _ hχ _ hu)
      (he'.trans h₄) (he'.trans (h₅.trans (by linarith only [hp]))) h₆ rfl hxo hy hz

end Oscillation
end DelayedHopf
