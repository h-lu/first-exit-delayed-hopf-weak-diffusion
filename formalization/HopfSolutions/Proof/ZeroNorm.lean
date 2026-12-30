module

public import HopfSolutions.Proof.ZeroSupport

/-! Continuity up to closed edges and conversion between the corrected and raw norms. -/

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

namespace Estimates
variable (h : Scene a b η χ χ₀ ρ κ C K L H F)

lemma continuous (hS : S ⊆ h.region) (hp : ∀ t ∈ S, Atlas.Region a F ρ t p) (i : Channel) :
    ContinuousOn (size h p i) S := by
  unfold size measure pnorm
  apply continuousOn_finsetSum
  intro d _
  have hu := ((h.slice.solved.2.1.good.cont i 0 d).mono hS).div_const ((η:ℂ)^2)
  have hv : ContinuousOn (fun t => correction a η χ h.X t (h.P p t) i d) S :=
    fun t ht => (correction_D h.ep (h.packetD (hS ht).1 (hp _ ht)) a χ h.X i d).continuousAt.continuousWithinAt
  exact ((hu.sub (continuousOn_const (c := forced a h.X i d))).sub hv).norm.mul
    (((rad_cont F b η).comp Complex.continuous_re).continuousOn.pow d)

lemma size_nn (ht : t ∈ h.region) (p : Patch) (i : Channel) :
    0 ≤ size h p i t := pnorm_nn (h.wpos ht.1).le _ _

lemma error_nn (ht : t ∈ h.region) (i : Channel) : 0 ≤ error h i t := pnorm_nn (h.wpos ht.1).le _ _

lemma build (ht : t ∈ h.region) (i : Channel) (hx : F.left ≤ x) :
    Path h i t (Icc x t.re) := by
  have hv := velocity_slope h.valid i 0
  exact ⟨h.slice,hv.1,fun _ hs => (slab_back ..).stays ht hv ⟨hx.trans hs.1,hs.2⟩⟩

end Estimates

open Estimates

namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (q : Prepared h)
include q

lemma raw (ht : t ∈ h.region) (hp : Atlas.Region a F ρ t p) (i : Channel) :
    Estimates.error h i t ≤ size h p i t + correctionCost a L*η*amp (F.dist a t)^2 := by
  have he : Estimates.gap h i t = Z h p i t + correction a η χ h.X t (h.P p t) i :=
    (sub_add_cancel _ _).symm
  rw [Estimates.error,he]
  exact (pnorm_add (h.wpos ht.1).le ..).trans (add_le_add le_rfl (q.algebraic_small ht hp i))

lemma corrected_size (ht : t ∈ h.region) (hp : Atlas.Region a F ρ t p) (i : Channel) :
    size h p i t ≤ Estimates.error h i t + correctionCost a L*η*amp (F.dist a t)^2 :=
  (pnorm_sub (h.wpos ht.1).le ..).trans (add_le_add le_rfl (q.algebraic_small ht hp i))

lemma load_size (ht : t ∈ h.region) (hp : Atlas.Region a F ρ t p)
    (i : Channel) (v : ℂ) :
    Estimates.measure h t (loading h p i t v) ≤
      2*(Estimates.measure h t (rest h p i t v) + 2*L^3*amp (F.dist a t)^2*Estimates.error h i.other t) +
        forcingCost a b ρ C K L H*η*amp (F.dist a t)^4 := by
  have hh := h.stage ht hp
  have hw := hh.radius.le
  apply (pnorm_add hw ..).trans
  rw [pnorm_scale]
  exact add_le_add (mul_le_mul ((velocity_slope h.valid i 0).bound h.valid)
    ((pnorm_add hw ..).trans (add_le_add le_rfl (off_le hh.base hw h.beta_bound le_rfl i)))
    (pnorm_nn hw _ _) (by norm_num)) (q.forcing_bound ht hp i)
end Prepared

end ZeroMode
end DelayedHopf
