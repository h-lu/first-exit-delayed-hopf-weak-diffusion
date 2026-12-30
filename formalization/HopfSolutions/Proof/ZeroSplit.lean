module

public import HopfSolutions.Proof.ZeroCorrection

/-! Separation of the diagonal reaction, the coupling, and the error after algebraic subtraction. -/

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

def remainder0 (η χ : ℝ) (P : Field.Packet) (J : Jet) : Jet :=
  betaLoad χ (reaction η false J - tangent (duo 1 P) (Scaled.spike 0 (bottom η J)))

lemma split (a : Data) (η χ : ℝ) (t : ℂ) (P : Field.Packet) (J : Jet) (i : Channel) :
    slowLoad a η χ t J i =
      interaction a η χ t P i (bottom η J) + remainder0 η χ P J i 0 := by
  funext d
  simp only [slowLoad,loadPart,interaction,diagonalPart,offPart,mix,remainder0,betaLoad,
    Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,zero_tangent]
  ring

lemma mix_add (χ : ℝ) (i : Channel) (f g w : Field.Series) :
    mix χ i f (g+w) = mix χ i f g + mix χ i f w := by
  apply series_inj
  simp only [mix,series_plus,series_scale,series_times]
  ring

lemma diagonal_add (a : Data) (η χ : ℝ) (t : ℂ) (P : Field.Packet) (i : Channel)
    (f g : Field.Series) :
    diagonalPart a η χ t P i (f+g) =
      diagonalPart a η χ t P i f + diagonalPart a η χ t P i g := by
  rw [diagonalPart,diagonalPart,diagonalPart,mix_add,smul_add]
  abel

lemma load_split (a : Data) (η χ : ℝ) (X : Space) (t : ℂ)
    (P : Field.Packet) (J : Jet) (i : Channel) :
    let Z := corrected a η χ X t P J i
    let A := correction a η χ X t P i
    slowLoad a η χ t J i = interaction a η χ t P i (forced a X) +
      diagonalPart a η χ t P i Z + diagonalPart a η χ t P i A +
      offPart χ P i (offset a η X J i.other) + remainder0 η χ P J i 0 := by
  have hh : bottom η J i = corrected a η χ X t P J i +
      correction a η χ X t P i + forced a X i := by rw [corrected,sub_add_cancel,offset,sub_add_cancel]
  have hv : bottom η J i.other = offset a η X J i.other + forced a X i.other := by
    rw [offset,sub_add_cancel]
  rw [split]
  dsimp only [interaction,offPart]
  rw [hh,hv,diagonal_add,diagonal_add,mix_add]
  abel

def correctedLoad (a : Data) (η χ : ℝ) (X : Space) (m : ℕ) (t : ℂ)
    (P Q : Field.Packet) (J : Jet) (i : Channel) :=
  let c := velocity a i 0
  let A := correction a η χ X t P i
  second a η i c (project m (forced a X i + A)) +
    c • (diagonalPart a η χ t P i A + remainder0 η χ P J i 0 - correctionD a η χ X P Q i)

lemma split_corrected (he : 0 < η) (hs : Short m J)
    (a : Data) (χ : ℝ) (X : Space) (t : ℂ) (P Q : Field.Packet) (i : Channel) (d : ℕ) :
    let c := velocity a i 0
    let Z := corrected a η χ X t P J i
    fast a η i c * (bottom η J i d-forced a X i d) + second a η i c (bottom η J i) d +
      c*slowLoad a η χ t J i d - c*correctionD a η χ X P Q i d =
      fast a η i c * Z d + (second a η i c (project m Z) d +
        (c*(diagonalPart a η χ t P i Z d + offPart χ P i (offset a η X J i.other) d) +
          correctedLoad a η χ X m t P Q J i d)) := by
  have hz : project m (corrected a η χ X t P J i) =
      bottom η J i - project m (forced a X i + correction a η χ X t P i) := by
    rw [corrected,offset,sub_sub,projected_sub hs]
  dsimp only
  rw [load_split,hz]
  simp only [correctedLoad,second,spatial_sub,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul]
  have hv : corrected a η χ X t P J i d =
      bottom η J i d - forced a X i d - correction a η χ X t P i d := rfl
  rw [hv]
  linear_combination cancel he a χ X t (velocity a i 0) P i d

end ZeroMode
end DelayedHopf
