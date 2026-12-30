module

public import HopfSolutions.Proof.PatchContinuity
public import HopfSolutions.Proof.ReconSpatial
public import HopfSolutions.Proof.ShiftPrices

/-! A uniform bound on the gradient in the fast spatial variable. -/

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

lemma value_spatial (he : ShortRows m F₁) (hm : moments 2 F₁) (hu : Bounded m r freq F₁ A)
    (hr : 0 < r) (hz : |Z| ≤ r) (N₀ X) :
    ‖value m N₀ X Z (spaceD N₀ F₁)‖ ≤ (‖(N₀:ℂ)‖ + m/r)*A := by
  have hs := item_sum (m := m) (fun d _ => (hm.next N₀).sum d) N₀ X Z
  apply le_of_tendsto hs.norm
  apply Eventually.of_forall
  intro S
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ n ∈ S, (‖(N₀:ℂ)‖ + m/r)*(freq n * pnorm m r (fun d => F₁ d n)) := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [item,norm_mul,phase_norm,one_mul]
      exact (eval_le hz ..).trans (row_grad he hr ..)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hu S) (by positivity)


def gradCost (a : Data) := |(√a.D)⁻¹|+3

lemma grad_small (ha : a.Valid) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), η^2*(‖(N a η:ℂ)‖+(smallDegree η:ℝ)/width η) ≤ gradCost a := by
  filter_upwards [eta_small,Fast.mesh_one,
    (Packet.scale_N ha).abs.eventually_le_const (lt_add_one _)] with η he hm hn
  have hp := Fast.width_pos he.1
  have hη := he.1
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at hn
  have hh := Shift.mesh_loss ⟨he.1,he.2.1⟩ hm
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hh
  have hl : η^2*((smallDegree η:ℝ)/width η) ≤ 2 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [hh,sq_nonneg η]
  rw [mul_add,Complex.norm_intCast,gradCost]
  linarith only [hl,hn]

lemma grad_le (hr : 0 < r) (hz : |Z| ≤ r)
    (hp : Kept S m P) (hb : Budget m r A P)
    (hg : η^2*(‖(N a η:ℂ)‖+(m:ℝ)/r) ≤ gradCost a) (X) :
    ‖LocalPDE.grad (η^2) (draw m (N a η) X P) Z‖ ≤ gradCost a*A := by
  have he : ShortRows m (line P .direct) := fun d hd n => hp.1 .direct n d hd
  have hm := moments_kept hp .direct 2
  have hd : HasDerivAt (draw m (N a η) X P) _ Z := hm.deriv he (N a η) X Z
  rw [LocalPDE.grad,norm_smul,Real.norm_of_nonneg (sq_nonneg η),
    hd.deriv]
  apply (mul_le_mul_of_nonneg_left (value_spatial he hm (hb.bound _) hr hz _ _)
    (sq_nonneg η)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hg hb.nn

end Patch
end DelayedHopf
