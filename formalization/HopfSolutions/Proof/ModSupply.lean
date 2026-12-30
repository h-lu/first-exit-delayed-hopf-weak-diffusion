module

public import HopfSolutions.Proof.ModSeries

/-! The exact two shifted source series and their polynomial norms. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Modulated

open Tracks Cells Wiener Spectral
variable {a : Data} {η r s b A B C D R L χ χ₀ K : ℝ} {f g u v : ℤ → ℂ} {p q : ℤ → ℝ}
variable {X : Space} {i j l n : ℤ} {m k d : ℕ} {w z t e : ℂ} {F : Trace}
variable {U V : ℂ → Jet} {i₀ : Channel} {x y : ℝ}
lemma reflected_an {f : ℂ → ℂ} (h : AnalyticAt ℂ f (conj z)) :
    AnalyticAt ℂ (fun w => conj (f (conj w))) z := by
  have hr : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ f (conj w) :=
    (continuous_star.continuousAt (x := z)).tendsto.eventually h.eventually_analyticAt
  obtain ⟨S,hS,ho,hz⟩ := mem_nhds_iff.mp hr
  exact DifferentiableOn.analyticOnNhd (fun _ hw => (differentiableAt_conj_conj_iff.mpr
    (AnalyticAt.differentiableAt (hS hw))).differentiableWithinAt) ho z hz

lemma supply_an (ha : a.Valid) (hz : ‖z‖ < a.σ/4) (X : Space) (i d) :
    AnalyticAt ℂ (fun w => supply a X w i d) z := by
  rw [show a.σ/4=a.σ/2/2 by ring] at hz
  cases i
  · exact sample_an (source_strip ha) hz (half_pos ha.σ_pos) X d
  exact reflected_an (sample_an (source_strip ha) (by simpa : ‖conj z‖ < a.σ/2/2)
    (half_pos ha.σ_pos) X d)

lemma supply_bound (ha : a.Valid) (hz : ‖z‖ ≤ a.σ/4) (X : Space) (i d) :
    ‖supply a X z i d‖*(a.σ/4)^d ≤ a.μ*Initial.mass a.σ := by
  rw [supply,Field.coeff_size,show a.σ/4=a.σ/2/2 by ring]
  apply sample_bound (source_strip ha) _ (half_pos ha.σ_pos)
  rw [Field.coeff_size]
  linarith

open Growth

lemma supply_size (ha : a.Valid) (hz : ‖z‖ ≤ a.σ/4)
    (hr : r ∈ Icc 0 (a.σ/8)) (X : Space) (i m) :
    pnorm m r (supply a X z i) ≤ Fast.forcingCost a := by
  apply Edge.pbound (by have := ha.σ_pos; positivity : 0 < a.σ/4) hr.1 (by linarith [hr.2])
  exact fun d _ => supply_bound ha hz X i d

def forced (a : Data) (X : Space) (z : ℂ) (i : Channel) (d : ℕ) :=
  -(supply a X z i d / i.coeff a.Λ)

lemma forced_size (ha : a.Valid) (hz : ‖z‖ ≤ a.σ/4)
    (hr : r ∈ Icc 0 (a.σ/8)) (X : Space) (i m) :
    pnorm m r (forced a X z i) ≤ ZeroMode.sourceSize a := by
  apply Edge.pbound (by have := ha.σ_pos; positivity : 0 < a.σ/4) hr.1 (by linarith [hr.2])
  intro d _
  rw [forced,norm_neg,norm_div,Field.coeff_size,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (supply_bound ha hz X i d) (norm_nonneg _)

lemma source_exact (a : Data) (X : Space) (z : ℂ) (i : Channel) (d : ℕ) :
    i.coeff a.Λ * forced a X z i d = -supply a X z i d := by
  have h : i.coeff a.Λ ≠ 0 := norm_pos_iff.mp (by
    rw [Field.coeff_size]; exact norm_pos_iff.mpr Data.Valid.Λ_ne)
  rw [forced,mul_neg,mul_div_cancel₀ _ h]

end Modulated
end DelayedHopf
