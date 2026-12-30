module

public import HopfSolutions.Proof.InvertRoot

/-! Lower and upper tests for the corrected mass and the true observation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Invert

open Peak Spatial
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {d : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : ℝ → ℝ} {S : Set ℝ}

lemma Control.energy_dist (q : Control a b η χ u F e K ε h)
    (ha : a.Valid) (he : η ∈ Ioc 0 1) (hp : (plateau a η) ≤ 2) (hK : 0 < K)
    (hε : 0 < ε) (hk : K*η ≤ ε) :
    |DelayedHopf.energy u ((stamp a η χ) h) - (mass a b η χ u e F) h| ≤ 4*ε := by
  have hz := (average_le (ha.plateau_pos he.1) q.response).trans hp
  have ht : (average a b η χ u) h+η ≤ 3 := by linarith only [hz,he.2]
  apply q.err.trans
  linarith only [mul_le_mul_of_nonneg_left ht hε.le,(loss_range hK he.1 a).2,hk]

lemma Control.cdf_dist (q : Control a b η χ u F e K ε h)
    (ha : a.Valid) (he : η ∈ Ioc 0 1) (hp : (plateau a η) ≤ 2) (hK : 0 < K)
    (hε : 0 < ε) (hk : K*η ≤ ε) :
    |energy u ((stamp a η χ) h) - a.p*cdf a η h| ≤ 5*ε :=
  (abs_sub_le ..).trans ((add_le_add (q.energy_dist ha he hp hK hε hk) q.dist).trans_eq (by ring))

lemma tests (ha : a.Valid) (he : η ∈ Ioc 0 1) (hp : (plateau a η) ≤ 2) (hK : 0 < K)
    (hε : 0 < ε) (hk : K*η ≤ ε) (hl : r ∈ Ioo 0 (h₁/2)) (hρ : ρ ∈ Ioc 0 ρ₀)
    (hr : ε ≤ ρ^2/16) (hd : ε ≤ c/6)
    (hq : ∀ s ∈ Icc (-a.T) ((stamp a η χ) r), energy u s < ρ^2/2)
    (hy : ρ₀^2+c ≤ a.p*cdf a η (h₁/2))
    (hc : ∀ h ∈ Icc 0 h₁, Control a b η χ u F e K ε h)
    (h₀ : 0 < sc a η χ) :
    (∀ h ∈ Icc 0 r, (mass a b η χ u e F) h < ρ^2) ∧ ρ^2 < (mass a b η χ u e F) (h₁/2) ∧ ρ^2 < energy u ((stamp a η χ) (h₁/2)) := by
  have ht := hl.1.trans hl.2
  have ht' : h₁/2 ≤ h₁ := by linarith
  have hu := hc (h₁/2) ⟨ht.le,ht'⟩
  have hv := pow_le_pow_left₀ hρ.1.le hρ.2 2
  refine ⟨fun h hh => ?_,by linarith only [hd,hε,hy,hv,(abs_le.mp hu.dist).1],?_⟩
  · have h₁' := (hc h ⟨hh.1,hh.2.trans (hl.2.le.trans ht')⟩).energy_dist ha he hp hK hε hk
    have h₂ : -a.T ≤ (stamp a η χ) h := by
      rw [stamp]
      exact ha.zero_mem.1.trans (add_nonneg h₀.le (mul_nonneg (pow_pos he.1 3).le hh.1))
    have h₃ := hq _ ⟨h₂,(stamp_order he.1 a χ).monotone hh.2⟩
    linarith only [h₃,(abs_le.mp h₁').1,hr,hε]
  linarith only [hd,hε,hy,hv,(abs_le.mp (hu.cdf_dist ha he hp hK hε hk)).1]

end Invert
end DelayedHopf
