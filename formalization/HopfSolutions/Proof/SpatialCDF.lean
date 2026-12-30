module

public import HopfSolutions.Proof.SpatialEnvelope

/-! Uniform unshifted distribution estimates including both endpoints. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spatial

open Peak
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {j n : ℤ} {d m : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : Space → ℝ} {S : Set Space}

lemma scaled_cdf (ha : a.Valid) (hl : Lattice a g₀) (hd : 0 < δ) :
    ∃ r > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ h ∈ Icc 0 (2*g₀), ∀ y, |y-h| ≤ r →
      |a.p*cdf a η y - a.p*cdf a η h| < δ := by
  obtain ⟨r,hr,hh⟩ := Clock.cdf_uniform ha hl (div_pos hd ha.p_pos)
  refine ⟨r,hr,?_⟩
  filter_upwards [hh] with η ht h hx y hy
  rw [← mul_sub,abs_mul,abs_of_pos ha.p_pos]
  exact (lt_div_iff₀' ha.p_pos).mp (ht h hx y hy)

lemma cdf_close (ha : a.Valid) (hl : Lattice a b.g₀) (C K : ℝ) (hd : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ h ∈ Icc 0 (2*b.g₀), ∀ χ u F,
      Envelope a b η χ u F h C K →
      |mass a b η χ u .mixed F h-a.p*cdf a η h| < δ := by
  obtain ⟨r,hr,hh⟩ := scaled_cdf ha hl (half_pos hd)
  have ht : Tendsto (fun η => K*η) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using eta_tendsto.const_mul K
  have hz : Tendsto (fun η => |cut C η|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [abs_zero] using (cut_zero C).abs
  filter_upwards [hh,hz.eventually_le_const hr,ht.eventually_le_const (half_pos hd)]
    with η h₀ h₁ h₂ x hx χ u F hf
  have hu := h₀ _ hx (x+cut C η) (by rwa [add_sub_cancel_left])
  have hw := h₀ _ hx (x-cut C η) (by rwa [sub_right_comm,sub_self,zero_sub,abs_neg])
  exact abs_lt.mpr ⟨by linarith only [h₂,hf.1,(abs_lt.mp hw).1],
    by linarith only [h₂,hf.2,(abs_lt.mp hu).2]⟩

lemma Envelope.increase (hf : Envelope a b η χ u F h C K) (he : 0 < η) (hk : K ≤ M) :
    Envelope a b η χ u F h C M :=
  ⟨(sub_le_sub_left (mul_le_mul_of_nonneg_right hk he.le) _).trans hf.1,
    hf.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk he.le))⟩

end Spatial
end DelayedHopf
