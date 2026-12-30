module

public import HopfSolutions.Proof.BranchData
public import HopfSolutions.Proof.PoleSector

/-! The logarithm and powers on disks of fixed relative size inside the slit plane. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Branch

open Hyperbolic Slit Carrier

variable {a : Data} {η χ χ₀ c B T b x P Q : ℝ} {z w v : ℂ} {i : Side} {u : State}

variable {X : Space} {A : Waves} {W : Space → Factors} {F G : Factors} {δ : ℝ}

open DiskFlow Taylor
variable {k K r R H s l : ℝ} {p q : ℂ} {α β' : ℂ → ℂ} {j : Channel}

open Passage
variable {R₀ θ A₀ D ε : ℝ} {f g : ℝ → ℂ} {t d : ℂ}


structure Cone (a : Data) (r : ℝ) (z : ℂ) : Prop where
  valid : a.Valid
  pos : 0 < r
  norm : ‖z‖ = r
  dir : 0 ≤ (a.Λ*z).re

namespace Cone
variable (h : Cone a r z)
include h

lemma ne : z ≠ 0 := norm_pos_iff.mp (h.norm.symm ▸ h.pos)

lemma safe (hw : ‖w-z‖ ≤ a.p/8*r) :
    w ∈ Complex.slitPlane ∧ inside a w ∧ r/2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2*r := by
  obtain ⟨hn,hm⟩ := perturbed h.valid (norm_pos_iff.mpr h.ne) h.dir (by rwa [h.norm])
  have hh : a.p/8*r ≤ r/2 := by nlinarith [h.valid.p_lt_one,h.pos]
  have hg := norm_le_norm_sub_add z w
  rw [norm_sub_rev,h.norm] at hg
  exact ⟨inside_slit h.valid hn hm,hm,by linarith, by linarith [norm_le_norm_sub_add w z,h.norm,h.pos]⟩

lemma log_diff (hw : ‖w-z‖ ≤ a.p/8*r) :
    ‖Complex.log w - Complex.log z‖ ≤ (2/r)*‖w-z‖ := by
  let S := Metric.closedBall z (a.p/8*r)
  have he (v : ℂ) (hv : v ∈ S) : HasDerivAt Complex.log v⁻¹ v ∧ ‖v⁻¹‖ ≤ 2/r := by
    have hu := h.safe (by rwa [← dist_eq_norm] : ‖v-z‖ ≤ a.p/8*r)
    rw [norm_inv,← one_div ‖v‖,div_le_div_iff₀ ((half_pos h.pos).trans_le hu.2.2.1) h.pos]
    exact ⟨Complex.hasDerivAt_log hu.1,by linarith [hu.2.2.1]⟩
  have hs : z ∈ S := Metric.mem_closedBall_self (by have := h.pos; have := h.valid.p_pos; positivity)
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun v hv => (he v hv).1.differentiableAt)
    (fun v hv => by rw [(he v hv).1.deriv]; exact (he v hv).2) (convex_closedBall ..)
    hs (by rwa [← dist_eq_norm] at hw)

lemma slit : z ∈ Complex.slitPlane := cone_slit h.valid h.ne h.dir

lemma disk_inv (hf : Disk R (a.p/8*r) (fun x => f x-z)) :
    Disk R (2/r) (fun x => (f x)⁻¹) := by
  apply hf.shift (φ := fun w => w⁻¹) (f := f)
  intro w hw
  have hu := h.safe hw
  refine ⟨analyticAt_id.inv (Complex.slitPlane_ne_zero hu.1),?_⟩
  rw [norm_inv,← one_div,div_le_div_iff₀ ((half_pos h.pos).trans_le hu.2.2.1) h.pos]
  linarith [hu.2.2.1]

lemma disk_norm (hf : Disk R (a.p/8*r) (fun x => f x-z)) :
    Disk R (2*r) f :=
  hf.shift (f := f) (φ := id) fun _ hw => ⟨analyticAt_id,(h.safe hw).2.2.2⟩
end Cone

end Branch
end DelayedHopf
