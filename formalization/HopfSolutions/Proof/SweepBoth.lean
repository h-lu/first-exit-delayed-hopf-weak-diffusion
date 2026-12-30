module

public import HopfSolutions.Proof.SweepFlight

/-! The two conjugate centers together control both pole neighborhoods. -/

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


def Paired (h : Scene a b η χ χ₀ ρ κ C K L H F) : Prop :=
  ∃ k : Scene a b η χ χ₀ ρ κ C K L H F, Prepared k ∧
    ∀ z ∈ h.region, conj z ∈ k.region ∧ ∀ i,
      Estimates.error h i z = Estimates.error k i.other (conj z)

lemma paired {h k : Scene a b η χ χ₀ ρ κ C K L H F} (hk : Prepared k)
    (hx : k.X = h.X) (hc : k.ξ = conj h.ξ) (ht : k.endX = h.endX)
    (hu : EqOn h.U (reflect k.U) h.region) : Paired h := by
  refine ⟨k,hk,fun z hz => ⟨?_,fun i => ?_⟩⟩
  · rw [Scene.region,ht]
    exact slab_mirror hz
  have he (d) : Estimates.gap h i z d = conj (Estimates.gap k i.other (conj z) d) := by
    simp only [Estimates.gap,offset,Pi.sub_apply,bottom,Modulated.forced,map_sub,map_neg,
      coeff_conj,map_div₀,map_pow,Complex.conj_ofReal,hx,hc,Modulated.supply_rev]
    rw [hu hz,reflect,rev,neg_zero]
  unfold Estimates.error Estimates.measure pnorm
  simp only [he,Complex.conj_re,Complex.norm_conj]


namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (q : Prepared h)
include q


lemma direct_bound (hz : z ∈ h.region) (hu : upper a F ρ z) :
    Estimates.error h .direct z ≤
      upperCost a b χ₀ ρ C K L H * power (η/F.dist a z) := by
  have hr := h.range hz.1
  have ht := q.raw hz (in_upper h.shape h.size hz.1 hu) .direct
  obtain ⟨x,hx,hy,hz'⟩ := hu
  have hv : Flight h x z := ⟨hx,hz,hy,hz'⟩
  rw [amp_sq hr.rp,mul_assoc,← div_eq_mul_inv] at ht
  have hp := power_pos (div_pos h.ep hr.rp)
  rw [upperCost,add_mul,add_mul]
  exact (ht.trans (add_le_add (hv.direct q) (mul_le_mul_of_nonneg_left (power_ge hr)
    (correction_nn a L)))).trans (le_add_of_nonneg_right (mul_pos (opposite_pos h.valid
      h.level.Lpos) hp).le)

lemma upper_bound (hz : z ∈ h.region) (hu : upper a F ρ z) (i : Channel) :
    Estimates.error h i z ≤ upperCost a b χ₀ ρ C K L H * power (η/F.dist a z) := by
  cases i
  · exact q.direct_bound hz hu
  apply (q.opposite hz hu).trans
  rw [mul_div_assoc]
  have hn := line_nn h.valid b χ₀ ρ C H h.level.Kpos.le h.level.Lpos
  have hr := h.range hz.1
  exact mul_le_mul (le_add_of_nonneg_left (add_nonneg hn (correction_nn a L)))
    (power_ge hr) (div_pos h.ep hr.rp).le
    (upper_pos h.valid b χ₀ ρ C H h.level.Kpos.le h.level.Lpos).le

lemma tips (hk : Paired h) (hz : z ∈ h.region) (hu : upper a F ρ z ∨ upper a F ρ (conj z)) (i : Channel) :
    Estimates.error h i z ≤ upperCost a b χ₀ ρ C K L H * power (η/F.dist a z) := by
  rcases hu with hu|hu
  · exact q.upper_bound hz hu _
  obtain ⟨k,q',hv⟩ := hk
  rw [(hv _ hz).2,← dist_conj F a z]
  exact q'.upper_bound (hv _ hz).1 hu _
end Prepared

end Sweep
end DelayedHopf
