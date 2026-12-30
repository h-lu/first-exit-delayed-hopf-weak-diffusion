module

public import HopfSolutions.Proof.SweepCorrection

/-! Splitting the corrected motion into diagonal, off-diagonal and forcing terms. -/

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

lemma load_split (a : Data) (η χ : ℝ) (X : Space) (ξ : ℂ) (t : ℂ)
    (P : Field.Packet) (J : Jet) (i : Channel) :
    let Z := corrected a η χ X ξ t P J i
    let A := correction a η χ X ξ t P i
    slowLoad a η χ t J i = interaction a η χ t P i (Modulated.forced a X ξ) +
      diagonalPart a η χ t P i Z + diagonalPart a η χ t P i A +
      offPart χ P i (offset a η X ξ J i.other) + remainder0 η χ P J i 0 := by
  have hh : bottom η J i = corrected a η χ X ξ t P J i +
      correction a η χ X ξ t P i + Modulated.forced a X ξ i := by rw [corrected,sub_add_cancel,offset,sub_add_cancel]
  have hv : bottom η J i.other = offset a η X ξ J i.other + Modulated.forced a X ξ i.other := by
    rw [offset,sub_add_cancel]
  rw [split]
  dsimp only [interaction,offPart]
  rw [hh,hv,diagonal_add,diagonal_add,mix_add]
  abel

def correctedLoad (a : Data) (η χ : ℝ) (X : Space) (ξ : ℂ) (m : ℕ) (t : ℂ)
    (P Q : Field.Packet) (J : Jet) (i : Channel) :=
  let c := velocity a i 0
  let A := correction a η χ X ξ t P i
  second a η i c (project m (Modulated.forced a X ξ i + A)) +
    c • (diagonalPart a η χ t P i A + remainder0 η χ P J i 0 - correctionD a η χ X ξ P Q i)

lemma split_corrected (he : 0 < η) (hs : Short m J)
    (a : Data) (χ : ℝ) (X : Space) (ξ : ℂ) (t : ℂ) (P Q : Field.Packet) (i : Channel) (d : ℕ) :
    let c := velocity a i 0
    let Z := corrected a η χ X ξ t P J i
    fast a η i c * (bottom η J i d-Modulated.forced a X ξ i d) + second a η i c (bottom η J i) d +
      c*slowLoad a η χ t J i d - c*correctionD a η χ X ξ P Q i d =
      fast a η i c * Z d + (second a η i c (project m Z) d +
        (c*(diagonalPart a η χ t P i Z d + offPart χ P i (offset a η X ξ J i.other) d) +
          correctedLoad a η χ X ξ m t P Q J i d)) := by
  have hz : project m (corrected a η χ X ξ t P J i) =
      bottom η J i - project m (Modulated.forced a X ξ i + correction a η χ X ξ t P i) := by
    rw [corrected,offset,sub_sub,projected_sub hs]
  dsimp only
  rw [load_split a η χ X ξ t P J i,hz]
  simp only [correctedLoad,second,spatial_sub,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul]
  have hv : corrected a η χ X ξ t P J i d =
      bottom η J i d - Modulated.forced a X ξ i d - correction a η χ X ξ t P i d := rfl
  rw [hv]
  linear_combination cancel he a χ X ξ t (velocity a i 0) P i d

namespace Estimates
variable (h : Scene a b η χ χ₀ ρ κ C K L H F)

def Z (p : Patch) (i : Channel) (t : ℂ) : Field.Series :=
  corrected a η χ h.X h.ξ (t+delta a η h.X h.ξ) (h.P p t) (h.U t) i

def gap (i : Channel) (t : ℂ) : Field.Series := offset a η h.X h.ξ (h.U t) i

def forcing (p : Patch) (i : Channel) (t : ℂ) :=
  correctedLoad a η χ h.X h.ξ (bigDegree b η) (t+delta a η h.X h.ξ) (h.P p t) (h.Q p t) (h.U t) i

def couple (p : Patch) (i : Channel) (t : ℂ) :=
  offPart χ (h.P p t) i (gap h i.other t)

def diag (p : Patch) (i : Channel) (t : ℂ) :=
  diagonalPart a η χ (t+delta a η h.X h.ξ) (h.P p t) i (Z h p i t)

theorem evolves (g : Route a b η χ χ₀ h.B h.X h.ξ F h.G h.U h.V h.endX z (velocity a i 0) I)
    (hs : s ∈ I) (hp : Atlas.Region a F ρ (along z (velocity a i 0) s) p)
    (hd : d ≤ bigDegree b η) :
    let c := velocity a i 0
    let t := along z c s
    HasDerivWithinAt (fun y => Z h p i (along z c y) d)
      (fast a η i c * Z h p i t d + (second a η i c (project (bigDegree b η) (Z h p i t)) d +
        (c*(diag h p i t d + couple h p i t d) + forcing h p i t d))) I s := by
  have hh := (straight g hs hd).sub_const (Modulated.forced a h.X h.ξ i d)
  have ht := (correction_D h.ep (h.packetD (g.stays hs).1 hp) a χ h.X h.ξ i).on_line d
  have hv := hh.fun_sub ht.hasDerivWithinAt
  rw [split_corrected h.ep (g.short hs)] at hv
  exact hv
end Estimates

end Sweep
end DelayedHopf
