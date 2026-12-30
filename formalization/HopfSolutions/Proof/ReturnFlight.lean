module

public import HopfSolutions.Proof.ReturnInner

/-! The central corrected mode satisfies the reversible scalar inequality. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ReturnMap

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part
open ZeroMode ZeroMode.Estimates ZeroMode.Scalar

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N D : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}

def trackZ (h : Scene a b η χ χ₀ ρ κ C K L H F) (p : Patch) (z : ℂ) (s : ℝ) :=
  Z h p .direct (along z (ray a) s) 0

def trackR (h : Scene a b η χ χ₀ ρ κ C K L H F) (z : ℂ) (s : ℝ) :=
  Estimates.gap h .reflected (along z (ray a) s) 0

lemma track_D (g : Estimates.Path h .direct z I) (hs : s ∈ I)
    (hp : Atlas.Region a F ρ (along z (ray a) s) p) (v : ℂ) :
    HasDerivWithinAt (trackZ h p z)
      ((fast a η .direct (ray a)+ray a*v)*trackZ h p z s +
        load0 h p (along z (ray a) s) v) I s :=
  shifted_evolution h g hs hp v (Nat.zero_le _)

def trackGap (h : Scene a b η χ χ₀ ρ κ C K L H F) (z : ℂ) (s : ℝ) :=
  shiftedGap a η χ h.X (along z (ray a) s)

lemma flight_flow (q : ZeroMode.Prepared h) (ft : Flight h x z)
    (hi : I ⊆ Icc (x-ρ) z.re) :
    Flow η χ χ₀ (tipRate a b H) (innerCost a b χ₀ ρ C K L H) (ray a)
      (trackGap h z) (trackZ h .upper z) I := by
  refine ⟨velocity_norm h.valid _,(velocity_slope h.valid _ _).bound h.valid,
    (tipRate_pos h.hr h.level.Hpos).le,(inner_pos h).le,
    h.slice.phase,fun s _ => (along_deriv z (ray a) s).const_sub _,
    fun s hs => (ft.patch (hi hs)).slit,?_,fun s hs => ft.angle_sign (hi hs),?_⟩
  · intro s hs
    rw [trackGap,ft.equal (hi hs)]
    exact h.range (ft.route.triangle_at (hi hs))
  intro s hs
  have hh := hi hs
  refine ⟨_,_,track_D (ft.route.restrict hi) hs (ft.chart hh)
    (ZeroMode.principal χ (trackGap h z s)),?_,?_⟩
  · rw [Complex.add_re,ray,fast_re,zero_add]
  · rw [trackGap,ft.equal hh]
    exact inner_load q (ft.route.stays hh) (ft.top hh)

end ReturnMap
end DelayedHopf
