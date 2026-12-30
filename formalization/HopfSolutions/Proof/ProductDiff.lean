module

public import HopfSolutions.Proof.Iteration

/-! Pointwise stability of the actual reflected convolution under a common summable majorant. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Iteration


open Wiener Cells
variable {K M L D H : ℝ} {w : ℤ → ℝ} {f f' g g' : ℤ → ℂ}

lemma conv_diff (hw : Cells.Cover w K)
    (hm : 0 ≤ M) (hl : 0 ≤ L) (hd : 0 ≤ D) (hh : 0 ≤ H)
    (hf : ∀ i, ‖f i‖ ≤ M*w i) (hf' : ∀ i, ‖f' i‖ ≤ M*w i)
    (hg : ∀ i, ‖g i‖ ≤ L*w i) (hg' : ∀ i, ‖g' i‖ ≤ L*w i)
    (h₁ : ∀ i, ‖f i-f' i‖ ≤ D*w i) (h₂ : ∀ i, ‖g i-g' i‖ ≤ H*w i) (n : ℤ) :
    ‖conv f g n-conv f' g' n‖ ≤ (D*L+M*H)*K*w n := by
  have hs := (hw.sum.mul_left M).of_norm_bounded hf
  have hs' := (hw.sum.mul_left M).of_norm_bounded hf'
  have ht := (hw.sum.mul_left L).of_norm_bounded hg
  have ht' := (hw.sum.mul_left L).of_norm_bounded hg'
  have hu : Summable (fun p : Fiber n => f p.val.1*g p.val.2) := (prod_summable hs ht).subtype _
  have hu' : Summable (fun p : Fiber n => f' p.val.1*g' p.val.2) := (prod_summable hs' ht').subtype _
  rw [conv_fiber,conv_fiber,← hu.tsum_sub hu',mul_assoc]
  refine ((hu.sub hu').hasSum.norm_le_of_bounded
    ((hw.fiber n).mul_left (D*L+M*H)) ?_).trans
    (mul_le_mul_of_nonneg_left (hw.prod n) (by positivity))
  intro p
  let i := p.val.1
  let j := p.val.2
  change ‖f i*g j-f' i*g' j‖ ≤ (D*L+M*H)*(w i*w j)
  rw [show f i*g j-f' i*g' j = (f i-f' i)*g j + f' i*(g j-g' j) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,add_mul,mul_mul_mul_comm D L,mul_mul_mul_comm M H]
  exact add_le_add
    (mul_le_mul (h₁ i) (hg j) (norm_nonneg _) (mul_nonneg hd (hw.pos i).le))
    (mul_le_mul (hf' i) (h₂ j) (norm_nonneg _) (mul_nonneg hm (hw.pos i).le))

def lip (M K : ℝ) := 6*M^2*K^2

lemma forcing_diff (hw : Cells.Cover w K) (hk : 0 ≤ K)
    (hm : 0 ≤ M) (hd : 0 ≤ D) {S : Set ℂ} {u v : Trace} {z β : ℂ}
    (hu : Bound S w M u) (hv : Bound S w M v) (hz : z ∈ S) (hz' : conj z ∈ S)
    (hβ : ‖β‖ ≤ 2) (hh : ∀ i, ‖u z i-v z i‖ ≤ D*w i)
    (hc : ∀ i, ‖u (conj z) i-v (conj z) i‖ ≤ D*w i) (n : ℤ) :
    ‖Cells.forcing β u n z - Cells.forcing β v n z‖ ≤ lip M K * D * w n := by
  have h₁ (i : ℤ) : ‖refl u z i‖ ≤ M*w i := by
    simpa [refl,hw.even] using hu _ hz' (-i)
  have h₂ (i : ℤ) : ‖refl v z i‖ ≤ M*w i := by
    simpa [refl,hw.even] using hv _ hz' (-i)
  have h₃ (i : ℤ) : ‖refl u z i-refl v z i‖ ≤ D*w i := by
    rw [refl,refl,← map_sub,Complex.norm_conj]
    simpa only [hw.even] using hc (-i)
  have hi := conv_diff hw hm hm hd hd (hu _ hz) (hv _ hz) h₁ h₂ hh h₃
  have ht := conv_diff hw (by positivity) hm (by positivity) hd
    (hw.conv hm hm (hu _ hz) h₁) (hw.conv hm hm (hv _ hz) h₂)
    (hu _ hz) (hv _ hz) hi hh n
  rw [Cells.forcing,Cells.forcing,← mul_sub,norm_mul]
  exact (mul_le_mul hβ ht (norm_nonneg _) zero_le_two).trans_eq (by unfold lip; ring)

end Iteration
end DelayedHopf
