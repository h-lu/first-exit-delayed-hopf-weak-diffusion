module

public import HopfSolutions.Proof.ScaledTone
import Mathlib.Tactic.Module

/-! Trilinearity and the two remainders of the full cubic. -/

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

variable {D : ℝ} {Z : Jet}

lemma add₁ (h : Lines J) (g : Lines U) (w : Lines V) (z : Lines Z) :
    Tracks.triple (J+U) V Z = Tracks.triple J V Z + Tracks.triple U V Z := by
  have ht := triple_sub1 g w z (h.add g)
  rw [add_sub_cancel_right] at ht
  exact (eq_sub_iff_add_eq.mp ht).symm

lemma add₂ (h : Lines J) (g : Lines U) (w : Lines V) (z : Lines Z) :
    Tracks.triple J (U+V) Z = Tracks.triple J U Z + Tracks.triple J V Z := by
  have ht := triple_sub2 h w z (g.add w)
  rw [add_sub_cancel_right] at ht
  exact (eq_sub_iff_add_eq.mp ht).symm

lemma add₃ (h : Lines J) (g : Lines U) (w : Lines V) (z : Lines Z) :
    Tracks.triple J U (V+Z) = Tracks.triple J U V + Tracks.triple J U Z := by
  have ht := triple_sub3 h g z (w.add z)
  rw [add_sub_cancel_right] at ht
  exact (eq_sub_iff_add_eq.mp ht).symm

lemma tan_add (h : Lines J) (g : Lines U) (w : Lines V) :
    Tracks.tangent J (U+V) = Tracks.tangent J U + Tracks.tangent J V := by
  rw [Tracks.tangent,Tracks.tangent,Tracks.tangent,add₁ g w h h,add₂ h g w h,add₃ h h g w]
  abel

lemma tan_mul (h : Lines J) (g : Lines U) (z : ℂ) :
    Tracks.tangent J (z • U) = z • Tracks.tangent J U := by
  simp only [Tracks.tangent,triple_smul1 g h h,triple_smul2 h g h,triple_smul3 h h g,smul_add]

lemma cubic_sum (h : Lines J) (g : Lines U) :
    DelayedHopf.cubic (J+U) = DelayedHopf.cubic J + Tracks.tangent J U + Tracks.tangent U J + DelayedHopf.cubic U := by
  simp only [Tracks.cubic_eq,Tracks.tangent,add₁ h g (h.add g) (h.add g),
    add₂ h h g (h.add g),add₂ g h g (h.add g),add₃ h h h g,add₃ g h h g,
    add₃ h g h g,add₃ g g h g]
  abel

lemma cubic_smul (h : Lines J) (z : ℂ) :
    DelayedHopf.cubic (z • J) = z^3 • DelayedHopf.cubic J := by
  rw [Tracks.cubic_eq,Tracks.cubic_eq,triple_smul1 h (h.smul _) (h.smul _),
    triple_smul2 h h (h.smul _),triple_smul3 h h h,smul_smul,smul_smul]
  ring_nf

lemma tangent_smul (h : Lines J) (g : Lines U) (z w : ℂ) :
    Tracks.tangent (z • J) (w • U) = (z^2*w) • Tracks.tangent J U := by
  rw [tan_mul (h.smul _) g,Tracks.tangent,Tracks.tangent,
    triple_smul2 g h (h.smul _),triple_smul3 g h h,triple_smul1 h g (h.smul _),
    triple_smul3 h g h,triple_smul1 h (h.smul _) g,triple_smul2 h h g]
  module

lemma Mass.second (h : Mass m r J B) (g : Mass m r U C) (hr : 0 < r) :
    Mass m r (DelayedHopf.cubic (J+U) - DelayedHopf.cubic J - Tracks.tangent J U) (3*C^2*B+C^3) := by
  rw [cubic_sum h.lines g.lines,
    show DelayedHopf.cubic J + Tracks.tangent J U + Tracks.tangent U J + DelayedHopf.cubic U - DelayedHopf.cubic J - Tracks.tangent J U =
      Tracks.tangent U J+DelayedHopf.cubic U by abel]
  exact (g.tangent h hr).add (g.cubic hr) hr.le

lemma Mass.difference (h : Mass m r J B) (g : Mass m r U B)
    (w : Mass m r (J-U) C) (hr : 0 < r) : Mass m r (DelayedHopf.cubic J-DelayedHopf.cubic U) (3*B^2*C) := by
  have he : DelayedHopf.cubic J - DelayedHopf.cubic U = Tracks.triple (J-U) J J + Tracks.triple U (J-U) J +
      Tracks.triple U U (J-U) := by
    rw [Tracks.cubic_eq,Tracks.cubic_eq,triple_sub1 g.lines h.lines h.lines h.lines,
      triple_sub2 g.lines g.lines h.lines h.lines,triple_sub3 g.lines g.lines g.lines h.lines]
    abel
  rw [he]
  exact (((w.triple h h hr).add (g.triple w h hr) hr.le).add
    (g.triple g w hr) hr.le).mono (le_of_eq (by ring))

end Scaled
end DelayedHopf
