module

public import HopfSolutions.Proof.SendSharp

/-! Uniform pointwise comparison constants with a lower bound on the clearance only. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Emission

open Passage Tracks Spectral Carrier Scaled
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ} {n : ℤ}
variable {J : Jet} {G G' : Trace} {U V : ℂ → Jet} {S : Set ℂ} {u₀ : Trajectory}
variable {f g : ℤ → ℂ} {P Q : Modes} {o : Sample} {seq : ℕ → Sample} {Y : Inner}

open Completion
variable {h₀ g₀ : ℝ} {d₀ : UniformData a χ₀ h₀ g₀}
variable {ι : Type*} {l : Filter ι} {ω : ι → Sample} {ζ : ι → ℂ} {q : Bool}

open Hyperbolic

def Sharp (a : Data) (b : Setup) (χ₀ C r₀ : ℝ) :=
  ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ →
    ∀ A, CarrierPair a η χ A → ∀ W, ContinuedFamily a η χ A W →
      ∀ v, Corrector a χ v → ∀ X ∈ sublevel a η b.g₀,
        ∀ t : ℂ, ∀ r ∈ Ioc 0 r₀, Branch.Cone a r (shiftedGap a η χ X t) →
          b.Kstar*η/2 ≤ r → ∀ i j,
            ‖upperModel a η χ W v X t i j - diagonal a η χ X (shiftedGap a η χ X t) i j‖ ≤
              C / Real.sqrt r * (cube r + logPrice η r)

def Available (a : Data) (b : Setup) (χ₀ : ℝ) :=
  ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ Sharp a b χ₀ C r₀

theorem available (ha : a.Valid) (hl : Lattice a g₀) (hc : 0 < χ₀) :
    ∃ M : ℝ, ∀ b : Setup, b.g₀ = g₀ → M ≤ b.Kstar → Available a b χ₀ := by
  obtain ⟨R,K,hR,hK,hi⟩ := Branch.inputs ha hl
  obtain ⟨B,C,H,δ,θ,r₀,ε,hB,hC,hH,hr,he,ht⟩ := Branch.tip_family ha hK hc
  obtain ⟨L,hL,hv⟩ := Field.corrector_bound a χ₀
  refine ⟨2/ε^2,fun b hg hk => ⟨_,r₀,sharp_pos a hc hK hB hC hH hL,hr,?_⟩⟩
  subst g₀
  filter_upwards [hi,eta_small] with η hu hη χ hχ A hA W hW v hV X hX t r h hz hs i j
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos he)).mp hk) hη.1.le
  have hx : Real.sqrt (η/r) ≤ ε :=
    Real.sqrt_le_iff.mpr ⟨he.le,(div_le_iff₀ h.1).mpr
      (by linarith only [hh,mul_le_mul_of_nonneg_left hs (sq_nonneg ε)])⟩
  have hi' := hu X (Clock.sublevel_mono a η (by linarith [hl.1] : b.g₀ ≤ 3*b.g₀) hX)
  have h' := (ht hi' hA hW hη.1 hχ hz h.2 hx).self_of_nhds
  rw [(corrector_unique a χ).unique hV (corrector_valid a χ)]
  exact sharp_model h' (mul_pos (Branch.portion_pos ha hR hK) h.1).le hc hL (hv χ hχ) i j

structure Configuration (d₀ : UniformData a χ₀ h₀ g₀) (b : Setup) (B : ℝ) : Prop where
  fit : d₀.Fits B b
  pos : 0 < B
  sharp : Available a b χ₀

end Emission
end DelayedHopf
