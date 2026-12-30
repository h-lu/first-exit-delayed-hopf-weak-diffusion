module

public import HopfSolutions.Proof.SegmentJoin

/-! The full forced spatial series on a spare disk, and the spatial operator in any direction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ZeroMode

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

def sourceSize (a : Data) := 2*(a.μ*Initial.mass a.σ/‖a.Λ‖)

lemma source_pos (ha : a.Valid) : 0 < sourceSize a := by
  have := Initial.mass_pos ha.σ_pos
  have := ha.μ_pos
  have := norm_pos_iff.mpr (Data.Valid.Λ_ne (a := a))
  unfold sourceSize; positivity

lemma forced_size (ha : a.Valid) (hw : w ∈ Icc 0 (a.σ/4)) (X : Space) (i : Channel) (m : ℕ) :
    pnorm m w (forced a X i) ≤ sourceSize a := by
  have hs : StripBound (a.σ/2) (a.μ*Initial.mass a.σ) (Spectral.src a) := by
    apply Initial.strip_of ha.σ_pos
    intro j
    rw [src,Complex.norm_real,Real.norm_of_nonneg (ha.fhat_pos j).le]
    exact fhat_le ha j
  apply Edge.pbound (half_pos ha.σ_pos) hw.1 (by linarith [hw.2])
  intro d _
  have hh : ‖sourceTaylor a X d‖*(a.σ/2)^d ≤ a.μ*Initial.mass a.σ :=
    (Edge.series hs (half_pos ha.σ_pos) X d).2
  rw [forced,norm_neg,coeff_abs,norm_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hh (norm_nonneg _)

lemma source_exact (a : Data) (X : Space) (i : Channel) (d : ℕ) :
    i.coeff a.Λ * forced a X i d = -i.coeff (sourceTaylor a X d) := by
  have ht : a.Λ * (sourceTaylor a X d/a.Λ) = sourceTaylor a X d :=
    mul_div_cancel₀ _ Data.Valid.Λ_ne
  rw [forced,mul_neg]
  cases i
  · exact congrArg Neg.neg ht
  simpa only [Channel.coeff,map_mul,map_div₀] using! congrArg (fun z => -conj z) ht

lemma zero_at (η : ℝ) (J : Jet) (i : Channel) :
    bottom η J i = part false η J i 0 := by
  funext d
  simp [part,accepts,bottom,scale]

lemma Budget.zero (h : Budget η r m w K J) (i : Channel) : pnorm m w (bottom η J i) ≤ K := by
  rw [zero_at]
  exact h.even.single h.radius.le i 0

def second (a : Data) (η : ℝ) (i : Channel) (c : ℂ) :=
  spatial 0 (c*diffusion a η i)

lemma velocity_norm (ha : a.Valid) (i : Channel) : 1 ≤ ‖velocity a i 0‖ :=
  (velocity_slope ha i 0).1 ▸ Complex.re_le_norm (velocity a i 0)

lemma second_norm (ha : a.Valid) (he : 0 < η) (hc : ‖c‖ ≤ 3) (i : Channel) :
    ‖c*diffusion a η i‖ ≤ 3*(unitCost a * η^3) := by
  have hh := dxx_bound ha he i 0
  rw [dxx,norm_mul] at hh
  rw [norm_mul]
  exact mul_le_mul hc ((le_mul_of_one_le_left (norm_nonneg _) (velocity_norm ha i)).trans hh)
    (norm_nonneg _) (by norm_num)


lemma second_loss (h : Room a b η) (hH : 1 ≤ H)
    (hf : spatialFloor a b.Cstar H ≤ b.Rstar) (hw : b.Rstar*η ≤ w)
    (hc : ‖c‖ ≤ 3) (i : Channel) :
    loss (bigDegree b η) w 0 (c*diffusion a η i) ≤ b.Rstar*η := by
  have he := h.ep
  have hv := h.second hw i 0
  rw [dxx,norm_mul] at hv
  have hp := velocity_norm h.valid i
  have hr := h.lower hw
  have ht : ‖c*diffusion a η i‖ * (bigDegree b η:ℝ)/w ≤
      3*(unitCost a*η*(b.Cstar+1)) := by
    rw [norm_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 3))
    rw [← mul_div_assoc,← mul_assoc,← mul_assoc]
    gcongr
    exact hc.trans (le_mul_of_one_le_right (by norm_num) hp)
  rw [loss,norm_zero,zero_add]
  apply ht.trans
  have hq := unit_pos h.valid
  have hj := h.Cgt
  have hl : 3 ≤ 64*H^2 := by nlinarith
  unfold spatialFloor at hf
  linarith only [mul_le_mul_of_nonneg_right hf he.le,mul_le_mul_of_nonneg_right hl
    (show 0 ≤ unitCost a*(b.Cstar+2)*η by positivity),mul_pos hq he]

lemma second_cost (h : Room a b η) (hc : ‖c‖ ≤ 3) (hκ : 0 < κ) (hr : η ≤ r)
    (hw : 0 ≤ w) (hw' : 8*w ≤ κ*r) (i : Channel) (hf : pnorm m (κ*r/2) f ≤ B) :
    pnorm m w (second a η i c (project m f)) ≤
      3*spatialFactor a κ*(η/r)*B := by
  have he := h.ep
  have hr' := he.trans_le hr
  have hu := unit_pos h.valid
  have ht := second_norm h.valid he hc i
  apply (spatial_cost hw (show 0 < κ*r/2 by positivity) (by linarith) 0
    (c*diffusion a η i) f m).trans
  apply mul_le_mul _ hf (pnorm_nn (by positivity) _ _) (by unfold spatialFactor; positivity)
  rw [norm_zero,zero_mul,zero_div,zero_add]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht
    (by norm_num : (0:ℝ) ≤ 8)) (by positivity : 0 ≤ (κ*r/2)^2)).trans
  unfold spatialFactor
  field_simp
  nlinarith only [hr,mul_le_of_le_one_right he.le h.small.2,mul_pos hκ hr']
end ZeroMode
end DelayedHopf
