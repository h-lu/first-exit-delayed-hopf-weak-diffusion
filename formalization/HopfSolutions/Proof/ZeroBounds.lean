module

public import HopfSolutions.Proof.ZeroGlobal

/-! All five local estimates in the frozen statement, without changing the comparison radius. -/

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

open Estimates Scalar

def localCost (a : Data) (b : Setup) (χ₀ ρ C K L H : ℝ) :=
  max (2*oddFee a b ρ C K L H) (max (2*L) (2*zeroCost a b χ₀ ρ C K L H))

namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (q : Prepared h)
include q

lemma odd_frozen (ht : t ∈ h.region) (hp : Atlas.Region a F ρ t p)
    (hm : 2*oddFee a b ρ C K L H ≤ M) :
    JetBound (bigDegree b η) (F.rad b η t.re) (M*η/Real.rpow (F.dist a t) (3/2))
      (oddDifference (bigDegree b η) η (h.U t) (h.P p t)) := by
  have hr := h.range ht.1
  have hw := (h.wpos ht.1).le
  have hs := odd_estimate hw (h.carriers q.odd ht hp) (h.tail ht true)
  apply jet_le hs
  unfold improved
  rw [show order true = 3 by rfl,div_eq_mul_inv,← amp_three hr.rp]
  unfold oddFee at hm
  linarith only [mul_le_mul_of_nonneg_right hm (mul_pos h.ep (pow_pos hr.ap 3)).le]

omit q in
lemma even_frozen (ht : t ∈ h.region) (hm : 2*L ≤ M) :
    JetBound (bigDegree b η) (F.rad b η t.re) (M*η/F.dist a t) (highEven η (h.U t)) := by
  have hr := h.range ht.1
  have hs := (h.tail ht false).frozen (h.wpos ht.1).le
    (tail_short (h.slice.sol.solution.short _ ht.1) η false)
  rw [tail_even,show order false = 2 by rfl,amp_sq hr.rp] at hs
  apply jet_le hs
  rw [← mul_assoc,← mul_assoc,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm h.ep.le) (inv_pos.mpr hr.rp).le

theorem local_bounds (hx : h.endX = F.right) (hm : localCost a b χ₀ ρ C K L H ≤ M) :
    LocalBounds a b η χ h.W h.v h.X F h.U ρ M := by
  intro t ht
  have hz : t ∈ h.region := ⟨ht,hx.symm ▸ ht.2.1⟩
  have hp := Atlas.choose h.valid h.size F t
  have hr := h.range ht
  obtain ⟨ho,hg⟩ := max_le_iff.mp hm
  obtain ⟨hh,he⟩ := max_le_iff.mp hg
  have hs : zeroCost a b χ₀ ρ C K L H ≤ M := by linarith only [he,zero_pos h]
  refine ⟨hr.small,h.wpos ht,⟨_,(h.packet ht hp).models (h.rpos ht),q.odd_frozen hz hp ho⟩,
    even_frozen hz hh,?_,?_⟩
  · simp only [forced_eq]
    apply (add_le_add (q.global hz .direct) (q.global hz .reflected)).trans
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (power_pos (div_pos h.ep hr.rp)).le
  intro hu
  simp only [forced_eq]
  have hv := q.special hz hu
  have hf := mul_le_mul_of_nonneg_right hs h.ep.le
  exact ⟨hv.1.trans (div_le_div_of_nonneg_right hf hr.rp.le),fun hi => (hv.2 hi).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf
      (add_nonneg zero_le_one (Real.log_nonneg ((one_le_div h.ep).mpr hr.small)))) hr.rp.le)⟩
end Prepared

end ZeroMode
end DelayedHopf
