module

public import HopfSolutions.Proof.ZeroSteep

/-! Source bound for the tilted zero mode without any assumption of exact holomorphy. -/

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

def tiltCost (L : ℝ) := L + 3*L^2 + 3*(L^2+4*L^4) + 4
def oppositeCost (a : Data) (L : ℝ) := 2*tiltCost L/a.p*(6/a.p)

lemma tilt_ge (hl : 0 < L) : L ≤ tiltCost L := by
  unfold tiltCost; linarith [sq_nonneg L,pow_pos hl 4]

lemma opposite_pos (ha : a.Valid) (hl : 0 < L) : 0 < oppositeCost a L := by
  have := ha.p_pos
  have := hl.trans_le (tilt_ge hl)
  unfold oppositeCost; positivity

structure Prepared (h : Scene a b η χ χ₀ ρ κ C K L H F) : Prop where
  spare : κ ≤ a.σ/2
  source : sourceSize a ≤ K
  defect : Real.exp (-h.B/η) ≤ η^3
  odd : oddRoom a b ρ C K H ≤ b.Kstar

lemma slow_size (hb : Budget η r m w L J) (hc : ‖beta χ‖ ≤ L)
    (ht : Detuning a η L t) (i : Channel) :
    pnorm m w (slowLoad a η χ t J i) ≤ (L^2+4*L^4)*r⁻¹ := by
  have hh := (hb.reaction_even.by_beta hc).single hb.radius.le i 0
  rw [amp_sq hb.range.rp] at hh
  apply (pnorm_add hb.radius.le ..).trans
  rw [pnorm_scale]
  apply (add_le_add (mul_le_mul ht.size (Budget.zero hb i) (pnorm_nn hb.radius.le _ _)
    hb.Kpos.le) hh).trans
  have hv := (one_le_inv₀ hb.range.rp).mpr hb.range.cap
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg L)]

namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}

variable (q : Prepared h)
include q

lemma forced_bound (ht : t ∈ triangle a F.left F.right) (i : Channel) :
    pnorm (bigDegree b η) (κ*F.dist a t/2) (Scaled.forced a h.X i) ≤ L := by
  have hr := (h.rpos ht)
  have hw := (mul_le_of_le_one_right h.level.disk.le (dist_cap F a t)).trans q.spare
  exact (forced_size h.valid ⟨(half_pos hr).le,by linarith⟩ h.X i _).trans
    (q.source.trans h.level.base)

lemma load (ht : t ∈ h.region) (hc : ‖c‖ ≤ 3) (i : Channel) :
    let R := Tracks.defect a (Growth.coeff a b η χ h.X) h.U h.V t
    pnorm (bigDegree b η) (F.rad b η t.re)
      (rawLoad a η χ h.X (bigDegree b η) t c i (h.U t) R) ≤ tiltCost L / F.dist a t := by
  have hr := h.range ht.1
  have hw := h.wpos ht.1
  have hb := (h.budget _ ht).up h.level.base
  have hf := q.forced_bound ht.1 i
  have hg := second_cost h.hr hc h.level.disk hr.small hw.le (h.spare _ ht.1) i hf
  have hh := slow_size hb h.beta_bound (h.tune t ht.1) i
  have hd := defect_size h.valid h.ep hc hw (h.slice.defect_bound ht) q.defect i
  have hl := h.level.Lpos
  have he := h.ep
  have hy := (one_le_inv₀ hr.rp).mpr hr.cap
  have hp : 0 < (F.dist a t)⁻¹ := inv_pos.mpr hr.rp
  have ht' : 3*spatialFactor a κ*(η/F.dist a t)*L ≤ 3*L^2*(F.dist a t)⁻¹ := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left h.level.cost (by norm_num : (0:ℝ) ≤ 3))
        ((div_le_one hr.rp).mpr hr.small |>.trans hy) (div_nonneg he.le hr.rp.le)
        (by positivity)) hl.le)
    exact le_of_eq (by ring)
  apply (pnorm_add hw.le ..).trans
  apply (add_le_add (pnorm_add hw.le ..) hd).trans
  rw [pnorm_scale]
  apply (add_le_add (add_le_add (hg.trans ht') (mul_le_mul hc hh (pnorm_nn hw.le _ _)
    (by norm_num))) le_rfl).trans
  rw [tiltCost,div_eq_mul_inv]
  linarith only [hr.eta.trans hy,mul_pos hl hp]
end Prepared

end ZeroMode
end DelayedHopf
