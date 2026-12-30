module

public import HopfSolutions.Proof.RadialComparison

/-! The sharp three-halves carrier estimate on a closed inner subsegment. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Radial

open Passage Tracks Scaled Modal
open DelayedHopf.Growth hiding amp

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w s u L M D : ℝ}
variable {t z c : ℂ} {Z : ℝ → ℂ} {f g h : ℝ → ℝ} {F : Frame} {I : Set ℝ}

variable {Y₀ : ℝ → Field.Packet} {H₀ : ℝ → Quad} {P E : Field.Packet}

variable {v : Quad} {m d : ℕ}

structure InnerAt (a : Data) (b : Setup) (η χ K : ℝ) (F : Frame) (Z : ℝ → ℂ)
    (H₀ : ℝ → Quad) (Y₀ : ℝ → Field.Packet) (I : Set ℝ) (s : ℝ) : Prop where
  zD : HasDerivAt Z (-1) s
  clear : 0 ≤ (a.Λ*Z s).re ∨ 0 ≤ (a.Λ*conj (Z s)).re
  estimate : weight η (F.rad b η s) ‖Z s‖ ≤ factor a b * sumWeight η ‖Z s‖
  time : s ≤ F.right
  center : CentralD χ H₀ s (Z s)
  eqn : ∃ P E, Central η χ ‖Z s‖ (F.rad b η s) K (Z s) (H₀ s) (bigDegree b η) P ∧
    Evolution a η χ (bigDegree b η) P E Y₀ I s ∧
    Each (bigDegree b η) (F.rad b η s) E (K*price η ‖Z s‖)

def initialCost (K M : ℝ) := 4*(4*K*(6*K*M))
def finalCost (a : Data) (b : Setup) (K M : ℝ) :=
  4*K^2*innerCost a b K (initialCost K M)

lemma inner_start (hc : Central η χ r w K z v m P) (hm : 0 ≤ M)
    (hx : Each m w E (M*η)) :
    total (pnorm m w) (coords χ v E) * r ≤ initialCost K M * η := by
  have hp := hc.range.ap
  have hk := hc.kp
  have he := hc.range.ep
  apply (mul_le_mul_of_nonneg_right (hc.normalize hx) hc.range.rp.le).trans
  apply (mul_le_of_le_one_right (by positivity) hc.range.cap).trans
  unfold initialCost
  have ht := div_le_self (mul_pos (by norm_num : (0:ℝ) < 6) hk).le hc.range.a1
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ K*M*η by positivity)]

theorem inner (h : Room a b η) (hk : 1 ≤ K) (hl : ‖a.lam‖ ≤ K)
    (hf : spatialFloor a b.Cstar K ≤ b.Rstar) (hxy : x ≤ y)
    (hi : ∀ s ∈ Icc x y, InnerAt a b η χ K F Z H₀ Y₀ (Icc x y) s)
    (hm : 0 ≤ M) (hx : Each (bigDegree b η) (F.rad b η x) (Y₀ x) (M*η)) :
    Each (bigDegree b η) (F.rad b η y) (Y₀ y) (finalCost a b K M * improved η ‖Z y‖) := by
  have ht (s) (hs : s ∈ Icc x y) := (hi s hs).time
  have hc : ContinuousOn (Modal.amplitude b η χ F H₀ Y₀) (Icc x y) := by
    apply total_cont (Y₀ := fun s => coords χ (H₀ s) (Y₀ s)) (rad_cont ..).continuousOn
    intro s hs i j d hd
    obtain ⟨P,E,hg,hu,_⟩ := (hi s hs).eqn
    exact (coords_D hg.diag hg.nz (hi s hs).center hu i j d hd).continuousWithinAt
  obtain ⟨_,_,hu,_,_⟩ := (hi x (left_mem_Icc.mpr hxy)).eqn
  obtain ⟨_,_,hv,_,_⟩ := (hi y (right_mem_Icc.mpr hxy)).eqn
  have hh := integrate_inner (F := F) (Z := Z) h (zero_lt_one.trans_le hk) hxy hc
    (inner_start hu hm hx) (fun s hs => (hi s hs).zD)
    (fun s hs => by obtain ⟨_,_,he,_⟩ := (hi s hs).eqn; exact he.range)
    (fun s hs => (hi s hs).clear) (fun s hs => (hi s hs).estimate)
    (fun s hs => (poly (h.radius_pos F (ht s hs)).le _).sum_nn _)
    (fun s hs => by
      obtain ⟨_,_,hg,hu',he⟩ := (hi s hs).eqn
      exact amplitude_rate h hs ht hf hg (hi s hs).center hu' hl he)
  apply (hv.restore (Y₀ y)).mono
  apply (mul_le_mul_of_nonneg_left hh (mul_nonneg (by positivity) hv.range.ap.le)).trans_eq
  unfold improved finalCost
  rw [show amp ‖Z y‖^3 = amp ‖Z y‖ * amp ‖Z y‖^2 by ring,amp_sq hv.range.rp,div_eq_mul_inv]
  ring

end Radial
end DelayedHopf
