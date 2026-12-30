module

public import HopfSolutions.Proof.SweepOpposite

/-! Algebraic correction to the moving zero mode with the derivative taken at fixed displacement. -/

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

variable {P₀ : ℂ → Field.Packet}

def correction (a : Data) (η χ : ℝ) (X : Space) (ξ : ℂ) (t : ℂ) (P : Field.Packet) (i : Channel) :=
  (-(η:ℂ)/i.coeff a.Λ) • interaction a η χ t P i (Modulated.forced a X ξ)

def correctionD (a : Data) (η χ : ℝ) (X : Space) (ξ : ℂ) (P Q : Field.Packet) (i : Channel) :=
  (-(η:ℂ)/i.coeff a.Λ) •
    ((η:ℂ)^2 • Modulated.forced a X ξ i + mix χ i (meanD P Q i) (Modulated.forced a X ξ i) +
      mix χ i (offD P Q i) (Modulated.forced a X ξ i.other))

def corrected (a : Data) (η χ : ℝ) (X : Space) (ξ : ℂ) (t : ℂ) (P : Field.Packet) (J : Jet)
    (i : Channel) := offset a η X ξ J i - correction a η χ X ξ t P i

lemma correction_D (he : 0 < η) (hp : PacketD P₀ Q t) (a : Data) (χ : ℝ) (X : Space) (ξ : ℂ)
    (i : Channel) :
    SeriesD (fun z => correction a η χ X ξ (z+delta a η X ξ) (P₀ z) i)
      (correctionD a η χ X ξ (P₀ t) Q i) t := by
  have hh : SeriesD (fun z => shift a η (z+delta a η X ξ) • Modulated.forced a X ξ i) ((η:ℂ)^2 • Modulated.forced a X ξ i) t :=
    fun d => ((shift_D he a (t+delta a η X ξ)).comp_add_const _).mul_const _
  have hu (j : Side) : SeriesD (fun z => Field.pairP (P₀ z) i j) (pairD (P₀ t) Q i j) t :=
    (hp i j).mul (hp i.other j)
  exact ((hh.add (mix_D ((hu .plus).add (hu .minus)) χ i (Modulated.forced a X ξ i))).add
    (mix_D ((hp i .plus).mul (hp i .minus)) χ i (Modulated.forced a X ξ i.other))).scale _

lemma cancel (he : 0 < η) (a : Data) (χ : ℝ) (X : Space) (ξ : ℂ) (t c : ℂ) (P : Field.Packet)
    (i : Channel) (d : ℕ) :
    fast a η i c * correction a η χ X ξ t P i d =
      -(c*interaction a η χ t P i (Modulated.forced a X ξ) d) := by
  have hv := Complex.ofReal_ne_zero.mpr he.ne'
  have hh : i.coeff a.Λ ≠ 0 := norm_pos_iff.mp
    (by rw [coeff_abs]; exact norm_pos_iff.mpr Data.Valid.Λ_ne)
  rw [fast,correction,Pi.smul_apply,smul_eq_mul]
  field_simp

end Sweep
end DelayedHopf
