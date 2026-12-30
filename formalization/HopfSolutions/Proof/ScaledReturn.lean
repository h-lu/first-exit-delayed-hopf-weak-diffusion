module

public import HopfSolutions.Proof.ScaledHarmonic

/-! The two unstarred and one starred return terms recover the entire quintic, including reflection. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Scaled

open Passage Tracks Growth Spectral Carrier

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ R₀ x y w Y : ℝ}
variable {t z : ℂ} {i : Channel} {j : Side} {p : Patch} {F₀ : Frame}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad}
variable {m d : ℕ} {n l : ℤ} {q : Bool} {J U V : Jet} {f g : Field.Series} {P Q : Field.Packet}

lemma returned (a : Data) (χ : ℝ) (P : Field.Packet) (i : Channel) (j : Side) :
    (-i.coeff (beta χ)) • tangent (duo 1 P) (duo 3 (thirdP a χ P)) i (lane i j) =
      Field.Gp a χ P i j := by
  unfold Field.Gp
  congr 1
  apply series_inj
  simp only [tangent,duo_triple,Pi.add_apply,tone_triple]
  cases i <;> cases j <;> norm_num [lane,Side.sign,Channel.other,Side.other,
    thirdP,block,Field.pairP,series_times,series_scale,series_plus,map_mul,map_ofNat] <;> ring

def mean (P : Field.Packet) : Channel → Field.Series := fun i =>
  Field.pairP P i .plus + Field.pairP P i .minus

def cross (P : Field.Packet) : Channel → Field.Series := fun i =>
  Rebuild.times (P i .plus) (P i .minus)

lemma zero_tangent (P : Field.Packet) (h : Channel → Field.Series) (i : Channel) :
    tangent (duo 1 P) (spike 0 h) i 0 =
      (2:ℂ) • Rebuild.times (mean P i) (h i) + (2:ℂ) • Rebuild.times (cross P i) (h i.other) := by
  have a (j) := tone_lines 1 j P
  have b := spike_lines 0 h
  apply series_inj
  simp only [tangent,duo,add₁ (a _) (a _) ((a _).add (a _)) b,add₁ (a _) (a _) b ((a _).add (a _)),
    add₂ b (a _) (a _) ((a _).add (a _)),add₂ (a _) (a _) (a _) b,add₃ b (a _) (a _) (a _),
    add₃ (a _) b (a _) (a _)]
  cases i <;> norm_num [tone,Pi.add_apply,spike_triple,lane,Side.sign,Channel.other,
    mean,cross,Field.pairP,series_times,series_scale,series_plus,map_ofNat] <;> ring

end Scaled
end DelayedHopf
