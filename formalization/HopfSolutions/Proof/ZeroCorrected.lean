module

public import HopfSolutions.Proof.ZeroSplit

/-! Evolution of the fully corrected mean along its own characteristic. -/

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

def Z (p : Patch) (i : Channel) (t : ℂ) : Field.Series :=
  corrected a η χ h.X t (h.P p t) (h.U t) i

def gap (i : Channel) (t : ℂ) : Field.Series := offset a η h.X (h.U t) i

def forcing (p : Patch) (i : Channel) (t : ℂ) :=
  correctedLoad a η χ h.X (bigDegree b η) t (h.P p t) (h.Q p t) (h.U t) i

def couple (p : Patch) (i : Channel) (t : ℂ) :=
  offPart χ (h.P p t) i (gap h i.other t)

def diag (p : Patch) (i : Channel) (t : ℂ) :=
  diagonalPart a η χ t (h.P p t) i (Z h p i t)

theorem evolves (g : Route a b η χ χ₀ h.B h.X F h.G h.U h.V h.endX z (velocity a i 0) I)
    (hs : s ∈ I) (hp : Atlas.Region a F ρ (along z (velocity a i 0) s) p)
    (hd : d ≤ bigDegree b η) :
    let c := velocity a i 0
    let t := along z c s
    HasDerivWithinAt (fun y => Z h p i (along z c y) d)
      (fast a η i c * Z h p i t d + (second a η i c (project (bigDegree b η) (Z h p i t)) d +
        (c*(diag h p i t d + couple h p i t d) + forcing h p i t d))) I s := by
  have hh := (straight g hs hd).sub_const (forced a h.X i d)
  have ht := (correction_D h.ep (h.packetD (g.stays hs).1 hp) a χ h.X i).on_line d
  have hv := hh.fun_sub ht.hasDerivWithinAt
  rw [split_corrected h.ep (g.short hs)] at hv
  exact hv
end Estimates

end ZeroMode
end DelayedHopf
