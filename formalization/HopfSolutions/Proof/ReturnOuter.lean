module

public import HopfSolutions.Proof.ReturnReflected

/-! Regular-edge coefficients of the scalar direct equation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ReturnMap

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part
open ZeroMode ZeroMode.Estimates ZeroMode.Scalar

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}

def slopeK (ρ L : ℝ) := 2*(diagonalCost L*amp ρ^2)
def crossK (ρ L : ℝ) := 2*(2*L^3*amp ρ^2)
def outerCost (a : Data) (b : Setup) (χ₀ ρ C K L H : ℝ) :=
  spatialK a b χ₀ ρ C K L H + |forcingCost a b ρ C K L H| * amp ρ^4
def withPenalty (a : Data) (b : Setup) (χ₀ ρ C K L H : ℝ) :=
  outerCost a b χ₀ ρ C K L H + penalty a (crossK ρ L) (reflectedK a b χ₀ ρ C K L H)

lemma outer_diag (ht : t ∈ h.region) (hr : ρ ≤ F.dist a t) :
    ‖rest h .outer .direct t 0 0‖ ≤ diagonalCost L*amp ρ^2*‖Z h .outer .direct t 0‖ := by
  have hs := h.stage ht (show Atlas.Region a F ρ t .outer from hr)
  rw [rest,zero_smul,sub_zero,diag,flat_diagonal]
  apply (at_zero hs.radius.le (diagonal_le hs.base hs.range hs.radius.le
    h.beta_bound hs.slope (flat_norm _ _ _).le .direct)).trans
  have hh := hs.range.ap
  have hl := h.level.Lpos
  have hv := amp_le h.level.pos hr
  unfold diagonalCost
  gcongr

lemma outer_load (q : ZeroMode.Prepared h) (ht : t ∈ h.region) (hr : ρ ≤ F.dist a t) :
    ‖load0 h .outer t 0‖ ≤ slopeK ρ L*‖Z h .outer .direct t 0‖ +
      outerCost a b χ₀ ρ C K L H*η + crossK ρ L*‖Estimates.gap h .reflected t 0‖ := by
  have hp : Atlas.Region a F ρ t .outer := hr
  have hh := (h.range ht.1).ap
  have hv := amp_le h.level.pos hr
  have hl := h.level.Lpos
  have he := h.ep
  have hd := outer_diag ht hr
  have hu : 2*L^3*amp (F.dist a t)^2 ≤ 2*L^3*amp ρ^2 := by gcongr
  have hw : amp (F.dist a t)^4 ≤ amp ρ^4 := by gcongr
  apply (norm_add_le ..).trans
  apply (add_le_add (spatial_cost q ht hp (ray_norm h.valid) .direct)
    (centered_load q ht hp .direct 0)).trans
  apply (add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hd (mul_le_mul_of_nonneg_right hu
      (norm_nonneg _))) (by norm_num)) (mul_le_mul_of_nonneg_left hw (by positivity)))).trans_eq
  simp only [Channel.other,outerCost,slopeK,crossK]
  ring

end ReturnMap
end DelayedHopf
