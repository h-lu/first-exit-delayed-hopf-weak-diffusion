module

public import HopfSolutions.Proof.ZeroOpposite

/-! The algebraic correction to the zero mode and its exact time derivative. -/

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

variable {P₀ : ℂ → Field.Packet}

def mix (χ : ℝ) (i : Channel) (f g : Field.Series) :=
  (-2*i.coeff (beta χ)) • Rebuild.times f g

def diagonalPart (a : Data) (η χ : ℝ) (t : ℂ) (P : Field.Packet)
    (i : Channel) (f : Field.Series) :=
  shift a η t • f + mix χ i (mean P i) f

def offPart (χ : ℝ) (P : Field.Packet) (i : Channel) (g : Field.Series) :=
  mix χ i (Scaled.cross P i) g

def interaction (a : Data) (η χ : ℝ) (t : ℂ) (P : Field.Packet) (i : Channel)
    (f : Channel → Field.Series) :=
  diagonalPart a η χ t P i (f i) + offPart χ P i (f i.other)

def correction (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) (P : Field.Packet) (i : Channel) :=
  (-(η:ℂ)/i.coeff a.Λ) • interaction a η χ t P i (forced a X)

def pairD (P Q : Field.Packet) (i : Channel) (j : Side) :=
  Rebuild.times (Q i j) (P i.other j) + Rebuild.times (P i j) (Q i.other j)

def meanD (P Q : Field.Packet) (i : Channel) := pairD P Q i .plus + pairD P Q i .minus

def offD (P Q : Field.Packet) (i : Channel) :=
  Rebuild.times (Q i .plus) (P i .minus) + Rebuild.times (P i .plus) (Q i .minus)

def correctionD (a : Data) (η χ : ℝ) (X : Space) (P Q : Field.Packet) (i : Channel) :=
  (-(η:ℂ)/i.coeff a.Λ) •
    ((η:ℂ)^2 • forced a X i + mix χ i (meanD P Q i) (forced a X i) +
      mix χ i (offD P Q i) (forced a X i.other))

def corrected (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) (P : Field.Packet) (J : Jet)
    (i : Channel) := offset a η X J i - correction a η χ X t P i

lemma shift_D (he : 0 < η) (a : Data) (t : ℂ) :
    HasDerivAt (shift a η) ((η:ℂ)^2) t := by
  have hv := Complex.ofReal_ne_zero.mpr he.ne'
  convert ((((hasDerivAt_id' t).const_mul ((η:ℂ)^3)).const_add (s₀ a η:ℂ)).sub_const
    (a.p:ℂ)).div_const (η:ℂ) using 1
  · rfl
  field_simp

lemma mix_D {f₀ : ℂ → Field.Series} (hf : SeriesD f₀ f t) (χ : ℝ) (i : Channel)
    (g : Field.Series) :
    SeriesD (fun z => mix χ i (f₀ z) g) (mix χ i f g) t := by
  have hh := (hf.mul (SeriesD.const g t)).scale (-2*i.coeff (beta χ))
  have hz : Rebuild.times (f₀ t) 0 = 0 := series_inj (by rw [series_times,series_zero,mul_zero])
  rw [hz,add_zero] at hh
  exact hh

lemma correction_D (he : 0 < η) (hp : PacketD P₀ Q t) (a : Data) (χ : ℝ) (X : Space)
    (i : Channel) :
    SeriesD (fun z => correction a η χ X z (P₀ z) i)
      (correctionD a η χ X (P₀ t) Q i) t := by
  have hh : SeriesD (fun z => shift a η z • forced a X i) ((η:ℂ)^2 • forced a X i) t :=
    fun d => (shift_D he a t).mul_const _
  have hu (j : Side) : SeriesD (fun z => Field.pairP (P₀ z) i j) (pairD (P₀ t) Q i j) t :=
    (hp i j).mul (hp i.other j)
  exact ((hh.add (mix_D ((hu .plus).add (hu .minus)) χ i (forced a X i))).add
    (mix_D ((hp i .plus).mul (hp i .minus)) χ i (forced a X i.other))).scale _

lemma cancel (he : 0 < η) (a : Data) (χ : ℝ) (X : Space) (t c : ℂ) (P : Field.Packet)
    (i : Channel) (d : ℕ) :
    fast a η i c * correction a η χ X t P i d =
      -(c*interaction a η χ t P i (forced a X) d) := by
  have hv := Complex.ofReal_ne_zero.mpr he.ne'
  have hh : i.coeff a.Λ ≠ 0 := norm_pos_iff.mp
    (by rw [coeff_abs]; exact norm_pos_iff.mpr Data.Valid.Λ_ne)
  rw [fast,correction,Pi.smul_apply,smul_eq_mul]
  field_simp

end ZeroMode
end DelayedHopf
