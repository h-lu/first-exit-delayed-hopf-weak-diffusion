module

public import HopfSolutions.Proof.SweepScene

/-! Uniform bounds for the translated carrier, its derivative and its defect on each patch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Passage Tracks Spectral Carrier Scaled Modal
open DelayedHopf.Growth hiding amp part
open Segment

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c ξ : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}

variable {n : ℤ}

namespace Scene
variable (h : Scene a b η χ χ₀ ρ κ C K L H F)
include h

lemma packet (ht : t ∈ triangle a F.left F.right) (hp : Atlas.Region a F ρ t p) :
    Moving.Point a η χ h.W h.v h.X h.ξ p t (κ*F.dist a t) (F.dist a t) C :=
  h.cover.patch ht hp

lemma packetD (ht : t ∈ triangle a F.left F.right) (hp : Atlas.Region a F ρ t p) :
    PacketD (h.P p) (h.Q p t) t :=
  fun i j d => (h.packet ht hp).differentiate i j d

lemma model (ht : t ∈ triangle a F.left F.right) (hp : Atlas.Region a F ρ t p) :
    Each (bigDegree b η) (F.rad b η t.re) (h.P p t) (2*C*amp (F.dist a t)) :=
  Moving.model_size (h.packet ht hp) (h.rpos ht) (Ioc_subset_Icc_self (h.wmem ht)) _

lemma stage (ht : t ∈ h.region) (hp : Atlas.Region a F ρ t p) :
    Stage a b η χ (t+delta a η h.X h.ξ) κ (F.rad b η t.re) (F.dist a t) L (h.P p t) (h.Q p t) (h.U t) := by
  have hq := h.packet ht.1 hp
  have hr := h.range ht.1
  have hw := h.rpos ht.1
  refine ⟨(h.budget t ht).up h.level.base,h.hr,h.beta_bound,
    (third_size h.slice.phase a).trans h.level.third,h.level.disk,h.spare _ ht.1,h.level.cost,
    h.tune _ ht.1,?_,?_,h.tail ht true⟩
  · exact (Moving.model_size hq hw ⟨(half_pos hw).le,le_rfl⟩ _).mono
      (mul_le_mul_of_nonneg_right h.level.main hr.ap.le)
  exact (Moving.speed_size hq hr hw ⟨half_pos hw,le_rfl⟩ h.slice.phase _).mono
    (mul_le_mul_of_nonneg_right h.level.speed (pow_pos hr.ap _).le)

lemma res (ht : t ∈ triangle a F.left F.right) (hp : Atlas.Region a F ρ t p) :
    Each (bigDegree b η) (F.rad b η t.re) (h.E p t) (L*price η (F.dist a t)) := by
  have ht' := h.range ht
  apply (Moving.residual_size (h.packet ht hp) ht'.rp (h.rpos ht)
    (Ioc_subset_Icc_self (h.wmem ht)) _).mono
  exact (le_of_eq (show 2*C*η*amp (F.dist a t)^5*Field.weight η (F.dist a t) =
    2*C*price η (F.dist a t) by unfold price; ring)).trans
      (mul_le_mul_of_nonneg_right h.level.main ht'.price_pos.le)

lemma start_dev (ht : t ∈ h.region) (hp : Atlas.Region a F ρ t p)
    (hr : ρ ≤ F.dist a t) :
    Mass (bigDegree b η) (F.rad b η t.re)
      (deviation a η χ (h.P p t) (h.U t)) (entryCost ρ L * η) := by
  have hg := h.stage ht hp
  apply (hg.high.add ((hg.S.smaller hg.radius.le hg.wk).neg) hg.radius.le).mono
  have hu : amp (F.dist a t) ≤ amp ρ :=
    by simpa only [one_div,amp] using one_div_le_one_div_of_le
        (Real.sqrt_pos.mpr h.level.pos) (Real.sqrt_le_sqrt hr)
  have hL := h.level.Lpos
  have he := h.ep
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.range.ap.le hu 3)
    (show 0 ≤ (L+8*L^4)*η by positivity)
  unfold entryCost
  linarith only [hq]
end Scene

end Sweep
end DelayedHopf
