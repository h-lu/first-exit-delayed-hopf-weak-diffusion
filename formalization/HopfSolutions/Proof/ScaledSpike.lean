module

public import HopfSolutions.Proof.ScaledTriple

/-! Exact harmonic bookkeeping via Arc.atom and the ordinary, unaliased convolution. -/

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

variable {Z : Jet} {D : ℝ}

def impulse (n : ℤ) (z : ℂ) : ℤ → ℂ :=
  z • (Arc.atom n : ℤ → ℂ)

lemma impulse_apply (n l : ℤ) (z : ℂ) :
    impulse n z l = if l = n then z else 0 := by
  simp [impulse,Arc.atom_apply]

lemma impulse_mult (n l : ℤ) (z w : ℂ) :
    conv (impulse n z) (impulse l w) = impulse (n+l) (z*w) := by
  have hw : Summable (w • (Arc.atom l : ℤ → ℂ)) := (Arc.summed _).mul_left _
  rw [impulse,impulse,impulse,conv_smul1 (Arc.summed _) hw,
    conv_smul2 (Arc.summed _) (Arc.summed _),smul_smul]
  exact congrArg ((z*w) • ·) (congrArg (fun u : Modes => (u : ℤ → ℂ)) (Arc.atom_mul n l))

lemma impulse_line (c : Channel → ℤ) (h : Channel → Field.Series) (i : Channel) (d : ℕ) :
    line (spike c h) i d = impulse (c i) (h i d) := by
  funext n
  rw [line,spike,impulse_apply]
  split <;> rfl

lemma spike_triple (c b e : Channel → ℤ) (f g h : Channel → Field.Series)
    (i : Channel) (n : ℤ) :
    Tracks.triple (spike c f) (spike b g) (spike e h) i n =
      if n = c i + b i + e i.other then
        Rebuild.times (f i) (Rebuild.times (g i) (h i.other)) else 0 := by
  funext d
  simp only [Tracks.triple,impulse_line,impulse_mult,impulse_apply]
  split
  · simp only [Rebuild.times,Finset.mul_sum,mul_assoc]
  simp

lemma tone_triple (k l s : ℤ) (j b e : Side) (P Q R : Field.Packet)
    (i : Channel) (n : ℤ) :
    Tracks.triple (tone k j P) (tone l b Q) (tone s e R) i n =
      if n = k*lane i j + l*lane i b + s*lane i.other e then
        Rebuild.times (P i j) (Rebuild.times (Q i b) (R i.other e)) else 0 := by
  exact spike_triple ..

lemma duo_triple (k l s : ℤ) (P Q R : Field.Packet) :
    Tracks.triple (duo k P) (duo l Q) (duo s R) =
      Tracks.triple (tone k .plus P) (tone l .plus Q) (tone s .plus R) +
      Tracks.triple (tone k .plus P) (tone l .plus Q) (tone s .minus R) +
      (Tracks.triple (tone k .plus P) (tone l .minus Q) (tone s .plus R) +
      Tracks.triple (tone k .plus P) (tone l .minus Q) (tone s .minus R)) +
      (Tracks.triple (tone k .minus P) (tone l .plus Q) (tone s .plus R) +
      Tracks.triple (tone k .minus P) (tone l .plus Q) (tone s .minus R) +
      (Tracks.triple (tone k .minus P) (tone l .minus Q) (tone s .plus R) +
      Tracks.triple (tone k .minus P) (tone l .minus Q) (tone s .minus R))) := by
  have h (j : Side) := tone_lines k j P
  have g (j : Side) := tone_lines l j Q
  have w (j : Side) := tone_lines s j R
  rw [duo,add₁ (h _) (h _) (duo_lines _ _) (duo_lines _ _)]
  simp only [duo,add₂ (h _) (g _) (g _) ((w _).add (w _)),add₃ (h _) (g _) (w _) (w _)]

end Scaled
end DelayedHopf
