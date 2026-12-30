module

public import HopfSolutions.Proof.StabilityImprove

/-! Compactness and backward inclusion for the shrinking comparison interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Stability

open DampingEnergy LocalPDE Persist Picard
variable {a : Data} {η χ s t r R x y z v δ ε A B C D H K M P c q b m j T : ℝ}
variable {u : Trajectory} {X : Space}
variable {w w' V V' g h e k Z W ξ ζ ω β : ℂ}
variable {U U' Y Y' F F' G G' : ℝ → ℝ → ℂ} {f g₀ h₀ : ℝ → ℂ}

def domain (η c x T : ℝ) :=
  {v : ℝ × ℝ | v.1 ∈ Icc (0:ℝ) T ∧ |v.2-x| ≤ region η c v.1}

lemma domain_compact (hc : 0 ≤ c) (η x T) : IsCompact (domain η c x T) := by
  have hh : IsClosed (domain η c x T) := (isClosed_Icc.preimage continuous_fst).inter
    (isClosed_le (f := fun v : ℝ × ℝ => |v.2-x|) (g := fun v => region η c v.1)
      (by fun_prop) (by unfold region; fun_prop))
  have h₀ : IsCompact (Icc (0:ℝ) T ×ˢ Icc (x-η/4) (x+η/4)) :=
    isCompact_Icc.prod isCompact_Icc
  apply h₀.of_isClosed_subset hh
  intro z hz
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hz.2.trans (region_le hc hz.1.1))
  exact ⟨hz.1,by linarith only [h₁],by linarith only [h₂]⟩

lemma region_anti (hc : 0 ≤ c) (η) : Antitone (region η c) :=
  fun _ _ h => sub_le_sub_left (mul_le_mul_of_nonneg_left h (by positivity)) _

lemma domain_prior (hc : 0 ≤ c) (ht : t ∈ Icc 0 T) (hy : |y-x| ≤ region η c t)
    (hs : s ∈ Icc 0 t) : (s,y) ∈ domain η c x T :=
  ⟨⟨hs.1,hs.2.trans ht.2⟩,hy.trans (region_anti hc η hs.2)⟩

def value (a : Data) (η χ : ℝ) (u : Trajectory) (s : ℝ) (p : ℝ × ℝ) :=
  separation a η χ u s p.1 p.2


lemma Context.value_cont (p : (Context a η χ u x s A K D H B M)) (ht : T ∈ (life η)) (c) :
    ContinuousOn (value a η χ u s) (domain η c x T) := by
  have hu : ContinuousOn (fun v : ℝ × ℝ => u (era η s v.1)) (domain η c x T) :=
    p.ground.sol.physical.1.comp (by unfold era; fun_prop)
      (fun _ hv => mem_Icc_of_Ioo (p.ground.time _ (Icc_subset_Icc_right ht.2 hv.1)))
  have hx : Continuous (fun v : ℝ × ℝ => (v.2:Space)) := by fun_prop
  have hh : Continuous (fun t => Picard.turn χ (plateau a η) t) :=
    continuous_iff_continuousAt.mpr fun _ => (turn_deriv ..).continuousAt
  exact ((hu.eval hx.continuousOn).sub
    (((hh.comp continuous_fst).mul ((u s).continuous.comp hx)).continuousOn)).norm

end Stability
end DelayedHopf
