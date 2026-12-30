module

public import HopfSolutions.Proof.ScaledProduct

/-! Bounds for full jets with all angular modes, without projecting a second time. -/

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

variable {D L : ℝ} {Z : Jet}

structure Mass (m : ℕ) (r : ℝ) (J : Jet) (B : ℝ) : Prop where
  lines : Lines J
  bound : Control m r freq J B

lemma Mass.nn (h : Mass m r J B) : 0 ≤ B := (h.bound .direct).nn

lemma Mass.mono (h : Mass m r J B) (hB : B ≤ C) : Mass m r J C :=
  ⟨h.lines,fun i => (h.bound i).le hB⟩

lemma Mass.add (h : Mass m r J B) (g : Mass m r U C) (hr : 0 ≤ r) :
    Mass m r (J+U) (B+C) :=
  ⟨h.lines.add g.lines,fun i => (h.bound i).add (g.bound i) hr freq_one⟩

lemma Mass.smul (h : Mass m r J B) (z : ℂ) : Mass m r (z • J) (‖z‖*B) := by
  refine ⟨h.lines.smul z,fun i S => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.bound i S) (norm_nonneg _))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => le_of_eq (show
    freq n * pnorm m r (z • J i n) = ‖z‖*(freq n*pnorm m r (J i n)) by
    rw [pnorm_scale,mul_left_comm])

lemma Mass.neg (h : Mass m r J B) : Mass m r (-J) B := by
  simpa using h.smul (-1:ℂ)

lemma Mass.sub (h : Mass m r J B) (g : Mass m r U C) (hr : 0 ≤ r) :
    Mass m r (J-U) (B+C) := by simpa [sub_eq_add_neg] using h.add g.neg hr

lemma Mass.single (h : Mass m r J B) (hr : 0 ≤ r) (i : Channel) (n : ℤ) :
    pnorm m r (J i n) ≤ B := by
  have hv : freq n * pnorm m r (J i n) ≤ B := by simpa [line] using h.bound i {n}
  exact (le_mul_of_one_le_left (pnorm_nn hr _ _) (freq_one _)).trans hv

lemma Mass.frozen (h : Mass m r J B) (hr : 0 ≤ r) (hs : Short m J) :
    JetBound m r (2*B) J := by
  apply from_finite hr hs
  intro S
  simp only [jet_eq,Finset.sum_add_distrib,two_mul]
  exact add_le_add (h.bound .direct _) (h.bound .reflected _)

lemma triple_lines (h : Lines J) (g : Lines U) (w : Lines V) :
    Lines (Tracks.triple J U V) := by
  intro i d
  unfold line Tracks.triple
  exact summable_sum fun j _ => summable_sum fun k _ =>
    Wiener.conv_summable (Wiener.conv_summable (h i j) (g i k)) (w i.other (d-j-k))

lemma Mass.triple (h : Mass m r J B) (g : Mass m r U C) (w : Mass m r V D)
    (hr : 0 < r) : Mass m r (Tracks.triple J U V) (B*C*D) := by
  refine ⟨triple_lines h.lines g.lines w.lines,fun i => ?_⟩
  rw [line_triple h.lines g.lines w.lines]
  have hh := (g.bound i).product (w.bound i.other) hr freq_one freq_one freq_one freq_mul
  rw [mul_assoc]
  exact (h.bound i).product hh hr freq_one freq_one freq_one freq_mul

lemma Mass.cubic (h : Mass m r J B) (hr : 0 < r) : Mass m r (cubic J) (B^3) :=
  (h.triple h h hr).mono (le_of_eq (by ring))

lemma Mass.tangent (h : Mass m r J B) (g : Mass m r U C) (hr : 0 < r) :
    Mass m r (Tracks.tangent J U) (3*B^2*C) :=
  (((g.triple h h hr).add (h.triple g h hr) hr.le).add
    (h.triple h g hr) hr.le).mono (le_of_eq (by ring))

def Each (m : ℕ) (r : ℝ) (P : Field.Packet) (B : ℝ) :=
  ∀ i j, pnorm m r (P i j) ≤ B

lemma Each.nn (h : Each m r P B) (hr : 0 ≤ r) : 0 ≤ B :=
  (pnorm_nn hr _ _).trans (h .direct .plus)

lemma Each.mono (h : Each m r P B) (hB : B ≤ C) : Each m r P C :=
  fun i j => (h i j).trans hB

lemma Each.add (h : Each m r P B) (g : Each m r Q C) (hr : 0 ≤ r) :
    Each m r (P+Q) (B+C) :=
  fun i j => (pnorm_add hr ..).trans (add_le_add (h i j) (g i j))

lemma Each.sub (h : Each m r P B) (g : Each m r Q C) (hr : 0 ≤ r) :
    Each m r (P-Q) (B+C) :=
  fun i j => (pnorm_diff hr ..).trans (add_le_add (h i j) (g i j))

end Scaled
end DelayedHopf
