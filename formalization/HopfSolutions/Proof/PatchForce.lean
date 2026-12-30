module

public import HopfSolutions.Proof.PatchPartial

/-! Only the cubic term contributes to the lost modes of a band-limited solution. -/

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

lemma summable_outside (hp : Summable p₁) (he : ∀ n, n ∉ S → p₂ n = p₁ n) :
    Summable p₂ := by
  have hd : Summable (p₂-p₁) := by
    apply summable_of_ne_finset_zero (s := S)
    intro n hn
    simp only [Pi.sub_apply,he _ hn,sub_self]
  simpa only [Pi.sub_apply,sub_add_cancel] using hd.add hp

lemma react_weight (hr : 0 ≤ r) (hk : 0 ≤ K)
    (hf : ∀ i, ‖F.factor i‖ ≤ K) (hp : Control m r freq P A) :
    Control m r freq (F.react P) (K*A) := by
  apply scale_control hp hk
  intro i n
  rw [Fast.System.react,pnorm_scale,mul_left_comm K]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hf i) (pnorm_nn hr ..)) (freq_pos n).le

lemma force_outside (hs : 0 ∈ S) (hp : Kept S m P) (hn : n ∉ S)
    (a b η χ X t i) :
    force a b η χ X t P i n = (actual a b η χ X).react (cubic P) i n := by
  have hu : n ≠ 0 := by rintro rfl; exact hn hs
  funext d
  simp [force,fastRhs,hu,hp.2 i n hn,actual,coefficients,Fast.System.react]

lemma force_bound (h : Conditions (actual a b η χ X) m r T K c M D)
    (hs : CoversRange S R) (hR : 0 < R) (hz : |Z| ≤ r)
    (hp : Kept S m P) (hb : Budget m r A P) (t) :
    let Q := force a b η χ X t P
    ‖draw m (N a η) X Q Z - partialSum S m (N a η) X Q Z‖ ≤ M*A^3/R := by
  have hr := h.radius
  have hw := react_weight hr.le h.cubic h.factor
    (cubic_est (hb.lines hr) hr hb.bound) .direct
  apply outside_error hz hs hR _ hw (fun n hn => force_outside hs.zero hp hn a b η χ X t .direct)
  intro d hd
  exact summable_outside (S := S) (hw.summed hr freq_one hd) (fun n hn =>
    congrFun (force_outside hs.zero hp hn a b η χ X t .direct) d)

end Patch
end DelayedHopf
