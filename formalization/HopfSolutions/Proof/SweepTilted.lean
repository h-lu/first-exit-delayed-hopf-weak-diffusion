module

public import HopfSolutions.Proof.SweepEquation

/-! Directional estimates for the displacement from the translated forced equilibrium. -/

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

def offset (a : Data) (η : ℝ) (X : Space) (ξ : ℂ) (J : Jet) (i : Channel) :=
  bottom η J i - Modulated.forced a X ξ i

def rawLoad (a : Data) (η χ : ℝ) (X : Space) (ξ : ℂ) (m : ℕ) (t c : ℂ) (i : Channel) (J U : Jet) :=
  second a η i c (project m (Modulated.forced a X ξ i)) + c • slowLoad a η χ t J i +
    defectLoad a η i c U

lemma offset_D (h : Route a b η χ χ₀ B X ξ F G U V u z c I)
    (hs : s ∈ I) (i : Channel) (hd : d ≤ bigDegree b η) :
    let t := along z c s
    let R := defect a (Sweep.coeff a b η χ X ξ) U V t
    let f := offset a η X ξ (U t) i
    HasDerivWithinAt (fun y => offset a η X ξ (U (along z c y)) i d)
      (fast a η i c*f d + (second a η i c (project (bigDegree b η) f) d +
        rawLoad a η χ X ξ (bigDegree b η) (t+delta a η X ξ) c i (U t) R d)) I s := by
  have hh := (raw_D h hs i hd).sub_const (Modulated.forced a X ξ i d)
  dsimp only
  convert hh using 1
  · rfl
  simp only [offset,projected_sub (h.short hs),rawLoad,second,spatial_sub,Pi.add_apply,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

structure Prepared (h : Scene a b η χ χ₀ ρ κ C K L H F) : Prop where
  spare : κ ≤ a.σ/4
  source : sourceSize a ≤ K
  defect : Real.exp (-h.B/η) ≤ η^3
  odd : oddRoom a b ρ C K H ≤ b.Kstar

namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}

variable (q : Prepared h)
include q

lemma forced_bound (ht : t ∈ triangle a F.left F.right) (i : Channel) :
    pnorm (bigDegree b η) (κ*F.dist a t/2) (Modulated.forced a h.X h.ξ i) ≤ L := by
  have hr := (h.rpos ht)
  have hw := (mul_le_of_le_one_right h.level.disk.le (dist_cap F a t)).trans q.spare
  exact (Modulated.forced_size h.valid h.center ⟨(half_pos hr).le,by linarith⟩ h.X i _).trans
    (q.source.trans h.level.base)

lemma load (ht : t ∈ h.region) (hc : ‖c‖ ≤ 3) (i : Channel) :
    let R := Tracks.defect a (Sweep.coeff a b η χ h.X h.ξ) h.U h.V t
    pnorm (bigDegree b η) (F.rad b η t.re)
      (rawLoad a η χ h.X h.ξ (bigDegree b η) (t+delta a η h.X h.ξ) c i (h.U t) R) ≤ tiltCost L / F.dist a t := by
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

end Sweep
end DelayedHopf
