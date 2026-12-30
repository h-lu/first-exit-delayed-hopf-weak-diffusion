module

public import HopfSolutions.Proof.PatchEnergy

/-! Local comparison including the two temporal endpoints and a translated observation point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Patch

open Tracks Spectral Passage Growth
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X : Space} {u : Trajectory} {i : Channel} {j n : ℤ} {d m : ℕ} {S : Finset ℤ}
variable {P Q J W : Jet} {U V : ℝ → Jet} {I : Set ℝ} {f g : ℕ → ℂ}

open Fast Band
variable {T₁ ε δ H L₀ A₀ B₀ K₀ : ℝ} {ζ : ℂ} {F : Fast.System}
variable {Y Z : ℝ → Jet} {q : ℝ → ℂ}
variable {α β₀ γ e d₀ d₁ v₀ : ℝ} {ξ ζ₀ z₀ z₁ c₀ c₁ : ℂ}
variable {V₀ : Variations} {I₀ : Set ℝ} {S₀ : Finset ℤ}

open Rebuild
variable {Z R₀ ξ₀ h h₀ g₀ C C₀ C₁ B₁ K₁ : ℝ} {N₀ : ℤ}
variable {F₁ F₂ : ℕ → ℤ → ℂ} {p₁ p₂ : ℤ → ℂ}

open LocalPDE
variable {Φ Ψ : ℝ → ℝ → ℂ} {f₁ f₂ : ℝ → ℂ}

structure Region (a : Data) (χ₀ η l h r K M H D ε y δ : ℝ) : Prop where
  valid : a.Valid
  eta : 0 < η
  upper : M ≤ K
  pos : 0 < ε
  initial : ε ≤ δ
  edge : LocalPDE.decay (η^2) r ≤ ε
  small : LocalPDE.decay (η^2) r ≤ 1/2
  height : r ∈ Icc 0 DampingEnergy.period
  width : 4*r ≤ 1
  window : Icc l h ⊆ a.window
  length : h-l ≤ eps η*y
  estimate : traceCost (K+M) H D * (Real.exp (lossRate a χ₀ K M*y)*ε) / η^2 ≤ δ^2

lemma central (p₀ : Approx a η χ X l h r M ε u Φ Ψ)
    (p : Region a χ₀ η l h r K M H D ε y δ) (hc : |χ| ≤ χ₀)
    (q₀ : Solution a η χ K H u)
    (hg : ∀ s ∈ Ioo l h, ∀ x ∈ Icc (-r) r, ‖LocalPDE.grad (η^2) (Φ s) x‖ ≤ D)
    (ht : t ∈ Icc l h) : ‖u t X-Φ t 0‖ ≤ δ := by
  have hr := p.height.1
  have hz : (0:ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr,hr⟩
  rcases (ht.1.trans ht.2).eq_or_lt with hh|hh
  · have he := (p₀.initial 0 hz).trans p.initial
    rwa [le_antisymm ht.2 (hh ▸ ht.1),← hh,norm_sub_rev,← show LocalPDE.lift X u l 0 = u l X
      by simp [LocalPDE.lift]]
  have g := p₀.error p.valid p.eta hc p.window hr p.edge p.upper q₀
  have ht' : t ∈ closure (Ioo l h) := by rw [closure_Ioo hh.ne]; exact ht
  have hi := (g.time 0 hz).norm
  rw [← closure_Ioo hh.ne] at hi
  suffices ‖(LocalPDE.lift X u-Φ) t 0‖ ≤ δ by simpa [LocalPDE.lift] using this
  refine le_on_closure (g := fun _ => δ) ?_ hi continuousOn_const ht'
  intro s hs
  have hs' := mem_Icc_of_Ioo hs
  refine le_of_sq_le_sq (le_trans ?_ p.estimate) (p.pos.le.trans p.initial)
  exact point p.eta ⟨hr,by linarith [p.width]⟩ p.small ((q₀.path p.window X r).smooth s hs)
    (p₀.smooth s hs) (g.bound s hs') (mul_pos (Real.exp_pos _) p.pos)
    (energy g p.width hs' p.eta p.length)
    (q₀.local_grad X s (inner_window p.window hs) r p.height) (hg s hs)

lemma compare (p₀ : Approx a η χ X l h R M ε u Φ Ψ)
    (p : Region a χ₀ η l h r K M H D ε y δ) (hc : |χ| ≤ χ₀)
    (q₀ : Solution a η χ K H u)
    (hg : ∀ s ∈ Ioo l h, ∀ x ∈ Icc (-R) R, ‖LocalPDE.grad (η^2) (Φ s) x‖ ≤ D)
    (ht : t ∈ Icc l h) (hz : |Z|+r ≤ R) :
    ‖u t (X+(Z:Space))-Φ t Z‖ ≤ δ := by
  have hh : ∀ s ∈ Ioo l h, ∀ x ∈ Icc (-r) r,
      ‖LocalPDE.grad (η^2) (move Z Φ s) x‖ ≤ D :=
    fun s hs x hx => by rw [move_grad]; exact hg s hs _ (move_in hz hx)
  simpa only [move,add_zero] using central (p₀.move hz) p hc q₀ hh ht

end Patch
end DelayedHopf
