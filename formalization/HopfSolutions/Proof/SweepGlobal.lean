module

public import HopfSolutions.Proof.SweepBoth

/-! Zero-mode estimate over the full slab using comparison on the compact middle region. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Passage Tracks Carrier Scaled Modal
open DelayedHopf.Growth hiding amp part
open Segment
open Spectral hiding second

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c ξ : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}

variable {n : ℤ}

open ZeroMode
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

open DelayedHopf.Sweep.Estimates Scalar

def centerSet (h : Scene a b η χ χ₀ ρ κ C K L H F) :=
  {z ∈ h.region | middle a F ρ z}

lemma compact_center (h : Scene a b η χ χ₀ ρ κ C K L H F) :
    IsCompact (centerSet h) :=
  (compact_region h).inter_right ((closed_left F ρ).union
    (isClosed_le Complex.continuous_im.abs continuous_const))

lemma central_step (h : Scene a b η χ χ₀ ρ κ C K L H F) (hz : z ∈ h.region)
    (hl : ¬left F ρ z) (ht : ¬(upper a F ρ z ∨ upper a F ρ (conj z)))
    (i : Channel) : inside a (centerSet h) z i := by
  have hx : F.left < z.re := lt_of_le_of_ne hz.1.1
    (fun e => hl (start_left h.shape h.size e.symm))
  unfold left at hl
  push Not at hl
  obtain ⟨x,hc,hy⟩ := hl
  have hv : |z.im| < a.Y-ρ := by
    rw [abs_lt]
    constructor
    · by_contra! he
      exact ht (.inr ⟨x,hc,hy.le,by rw [Complex.conj_im]; linarith⟩)
    by_contra! he
    exact ht (.inl ⟨x,hc,hy.le,he⟩)
  let u := max F.left (z.re - (a.Y-ρ-|z.im|))
  have hu : u < z.re := max_lt hx (sub_lt_self _ (sub_pos.mpr hv))
  refine ⟨u,hu,fun s hs => ⟨(build h hz i (le_max_left ..)).stays hs,Or.inr ?_⟩⟩
  rw [along_im]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr hs.2)]
  have hh := mul_le_of_le_one_right (neg_nonneg.mpr (sub_nonpos.mpr hs.2))
    ((velocity_slope h.valid i 0).2.trans h.valid.p_lt_one.le)
  linarith only [hh,(le_max_right F.left _).trans hs.1]

namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (q : Prepared h)
include q


omit q in
lemma middle_fees (h : Scene a b η χ χ₀ ρ κ C K L H F) :
    0 < leftCost a b ρ C K L H ∧ 0 < upperCost a b χ₀ ρ C K L H/power ρ :=
  ⟨through_pos a b ρ C K L H h.level.Kpos.le,
    div_pos (upper_pos h.valid b χ₀ ρ C H h.level.Kpos.le h.level.Lpos) (power_pos h.level.pos)⟩

lemma middle_contact (hk : Paired h) (hz : z ∈ centerSet h) (i : Channel) :
    Estimates.error h i z ≤ middleEntry a b χ₀ ρ C K L H*power η ∨
      inside a (centerSet h) z i := by
  have hp := power_pos h.ep
  have hm := middle_fees h
  have hr := far h.size hz.2
  by_cases hl : left F ρ z
  · exact Or.inl ((q.before hz.1 hl i).trans (mul_le_mul
      (le_add_of_nonneg_right hm.2.le) (power_unit h.ep (h.range hz.1.1).eta) h.ep.le
      (add_pos hm.1 hm.2).le))
  by_cases ht : upper a F ρ z ∨ upper a F ρ (conj z)
  · left
    apply (q.tips hk hz.1 ht i).trans
    rw [power_div h.ep (h.range hz.1.1).rp,← mul_div_assoc,mul_div_right_comm]
    have hh := upper_pos h.valid b χ₀ ρ C H h.level.Kpos.le h.level.Lpos
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_left hh.le (power_pos h.level.pos)
        (power_mono h.level.pos hr)).trans (le_add_of_nonneg_left hm.1.le)) hp.le
  exact Or.inr (central_step h hz.1 hl ht i)
end Prepared

namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (q : Prepared h)
include q


omit q in
lemma fees (h : Scene a b η χ χ₀ ρ κ C K L H F) :
    0 < middleCost a b χ₀ ρ C K L H ∧ 0 < upperCost a b χ₀ ρ C K L H :=
  ⟨through_pos a b ρ C K L H (add_pos (middle_fees h).1 (middle_fees h).2).le,
    upper_pos h.valid b χ₀ ρ C H h.level.Kpos.le h.level.Lpos⟩

omit q in
lemma zero_pos (h : Scene a b η χ χ₀ ρ κ C K L H F) :
    0 < zeroCost a b χ₀ ρ C K L H := add_pos (fees h).1 (fees h).2

theorem global (hk : Paired h) (hz : z ∈ h.region) (i : Channel) :
    Estimates.error h i z ≤ zeroCost a b χ₀ ρ C K L H * power (η/F.dist a z) := by
  have hr := h.range hz.1
  rcases sides a F ρ z with hm|hu
  · have he := (add_pos (middle_fees h).1 (middle_fees h).2).le
    have ht : Estimates.error h i z ≤ middleCost a b χ₀ ρ C K L H * power η :=
      q.through (compact_center h) (fun _ hv => hv.1) (fun _ hv => far h.size hv.2) he
        (power_unit h.ep hr.eta) (fun _ hv j => q.middle_contact hk hv j) ⟨hz,hm⟩ i
    exact ht.trans (mul_le_mul (le_add_of_nonneg_right (fees h).2.le)
      (power_less hr) (power_pos h.ep).le (zero_pos h).le)
  exact (q.tips hk hz hu i).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (fees h).1.le) (power_pos (div_pos h.ep hr.rp)).le)

end Prepared

end Sweep
end DelayedHopf
