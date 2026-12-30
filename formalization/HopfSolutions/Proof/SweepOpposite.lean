module

public import HopfSolutions.Proof.SweepTilted

/-! Sharp damping of the reflected zero mode on oblique rays. -/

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

def rawNorm (a : Data) (b : Setup) (η : ℝ) (F : Frame) (X : Space) (ξ : ℂ)
    (i : Channel) (U : ℂ → Jet) (z c : ℂ) (s : ℝ) :=
  pnorm (bigDegree b η) (F.rad b η s) (offset a η X ξ (U (along z c s)) i)

namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (q : Prepared h)
include q

omit q in
lemma steep_route (hz : z ∈ h.region) (hu : upper a F ρ z) :
    Route a b η χ χ₀ h.B h.X h.ξ F h.G h.U h.V h.endX z (steep a) (Icc F.left z.re) := by
  refine ⟨h.slice,(steep_parts a).1,fun s hs => ⟨steep_path h.shape h.size hz.1 hu hs,?_⟩⟩
  simpa [along,(steep_parts a).1] using hs.2.trans hz.2

lemma steep_step (hz : z ∈ h.region) (hu : upper a F ρ z) (hs : s ∈ Icc F.left z.re) :
    let f := rawNorm a b η F h.X h.ξ .reflected h.U z (steep a)
    Support f (Icc F.left z.re) s
      (-(a.p/η)*f s + tiltCost L*(1+3*(z.re-s)/η)/F.dist a z) := by
  have hr := steep_route hz hu
  have hv := steep_norm h.valid
  have he := hr.stays hs
  have hw := rad_lower F h.hr.Rpos h.ep h.hr.spare (hr.right hs)
  have ht := second_loss h.hr h.level.Hge h.room hw hv .reflected
  let J := fun y => offset a η h.X h.ξ (h.U (along z (steep a) y)) .reflected
  have hd := Radial.low (U := J) (c := fast a η .reflected (steep a))
    h.hr hs (fun _ hy => hr.right hy) ht (fun _ h' => offset_D hr hs .reflected h')
  rw [steep_rate] at hd
  have hl := q.load he hv .reflected
  have heq : (along z (steep a) s).re = s := by simp [along,(steep_parts a).1]
  dsimp only at hl
  rw [heq] at hl
  apply hd.le
  apply add_le_add le_rfl
  apply hl.trans
  rw [div_le_div_iff₀ (h.range he.1).rp (h.range hz.1).rp,mul_assoc]
  exact mul_le_mul_of_nonneg_left (back_ratio (h.range he.1) hv hs.2)
    (h.level.Lpos.le.trans (tilt_ge h.level.Lpos))

theorem opposite (hz : z ∈ h.region) (hu : upper a F ρ z) :
    pnorm (bigDegree b η) (F.rad b η z.re) (offset a η h.X h.ξ (h.U z) .reflected) ≤
      oppositeCost a L * η / F.dist a z := by
  let f := rawNorm a b η F h.X h.ξ .reflected h.U z (steep a)
  have hr := steep_route hz hu
  have hv := hz.1.1
  have hs : ContinuousOn f (Icc F.left z.re) :=
    pnorm_cont (U := fun y => offset a η h.X h.ξ (h.U (along z (steep a) y)) .reflected)
      _ (rad_cont ..).continuousOn (fun d hd s hp => (offset_D hr hp .reflected hd).continuousWithinAt)
  have ht : along z (steep a) F.left ∈ wall a F.left F.right :=
    ⟨hr.triangle_at (left_mem_Icc.mpr hv),by simp [along,(steep_parts a).1]⟩
  have hg := (h.start _ ht).zero .reflected
  rw [ht.2] at hg
  have h₁ := h.level.base.trans (tilt_ge h.level.Lpos)
  have hx : f F.left ≤ tiltCost L*η :=
    hg.trans (mul_le_mul_of_nonneg_right h₁ h.ep.le)
  have hh := tilt h.valid.p_pos h.valid.p_lt_one.le (h.level.Kpos.le.trans h₁)
    (h.range hz.1) hv hs hx (fun s h' => q.steep_step hz hu h')
  simpa only [f,rawNorm,along_top,oppositeCost] using hh
end Prepared

end Sweep
end DelayedHopf
