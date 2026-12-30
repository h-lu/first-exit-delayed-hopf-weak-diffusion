module

public import HopfSolutions.Proof.TrackProduct

/-! Subtraction and homogeneity for the full three-linear coefficient map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Tracks

open Passage Cells

variable {M : ℝ} {i : Channel} {n : ℤ} {d m : ℕ} {u w : Jet} {U V : ℂ → Jet} {S : Set ℂ}
open Wiener
variable {l : Jet}

def Lines (u : Jet) := ∀ i j, Summable (line u i j)
lemma Bound.lines (hu : Bound u M) : Lines u := hu.sum
lemma Lines.add (hu : Lines u) (hw : Lines w) : Lines (u+w) :=
  fun i j => (hu i j).add (hw i j)
lemma Lines.sub (hu : Lines u) (hw : Lines w) : Lines (u-w) :=
  fun i j => (hu i j).sub (hw i j)
lemma Lines.smul (hu : Lines u) (t : ℂ) : Lines (t • u) :=
  fun i j => (hu i j).mul_left t

section
open Arc
variable {p b r : ℤ → ℂ}

lemma conv_sub1 (hp : Summable p) (hb : Summable b) (hr : Summable r) :
    conv (p-b) r = conv p r - conv b r := by
  exact congrArg (fun u : Modes => (u : ℤ → ℂ))
    (show mul (pack hp-pack hb) (pack hr) = mul (pack hp) (pack hr) - mul (pack hb) (pack hr) by
      rw [map_sub]; rfl)

lemma conv_sub2 (hp : Summable p) (hb : Summable b) (hr : Summable r) :
    conv p (b-r) = conv p b - conv p r := by
  exact congrArg (fun u : Modes => (u : ℤ → ℂ)) (map_sub (mul (pack hp)) (pack hb) (pack hr))

lemma conv_smul1 (hp : Summable p) (hb : Summable b) (t : ℂ) :
    conv (t • p) b = t • conv p b := by
  exact congrArg (fun u : Modes => (u : ℤ → ℂ))
    (show mul (t • pack hp) (pack hb) = t • mul (pack hp) (pack hb) by rw [map_smul]; rfl)

lemma conv_smul2 (hp : Summable p) (hb : Summable b) (t : ℂ) :
    conv p (t • b) = t • conv p b := by
  exact congrArg (fun u : Modes => (u : ℤ → ℂ)) (map_smul (mul (pack hp)) t (pack hb))
end

lemma line_sub (u w : Jet) (i j) : line (u-w) i j = line u i j - line w i j := rfl
lemma line_smul (t : ℂ) (u : Jet) (i j) : line (t • u) i j = t • line u i j := rfl
variable {v : Jet}

lemma triple_sub1 (hu : Lines u) (hw : Lines w) (hl : Lines l) (hv : Lines v) :
    triple (v-u) w l = triple v w l - triple u w l := by
  funext i n d
  simp only [triple,Pi.sub_apply,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [line_sub,conv_sub1 (hv i j) (hu i j) (hw i k),
    conv_sub1 (conv_summable (hv i j) (hw i k)) (conv_summable (hu i j) (hw i k)) (hl i.other (d-j-k))]
  rfl

lemma triple_sub2 (hu : Lines u) (hw : Lines w) (hl : Lines l) (hv : Lines v) :
    triple u (v-w) l = triple u v l - triple u w l := by
  funext i n d
  simp only [triple,Pi.sub_apply,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [line_sub,conv_sub2 (hu i j) (hv i k) (hw i k),
    conv_sub1 (conv_summable (hu i j) (hv i k)) (conv_summable (hu i j) (hw i k)) (hl i.other (d-j-k))]
  rfl

lemma triple_sub3 (hu : Lines u) (hw : Lines w) (hl : Lines l) (hv : Lines v) :
    triple u w (v-l) = triple u w v - triple u w l := by
  funext i n d
  simp only [triple,Pi.sub_apply,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [line_sub,conv_sub2 (conv_summable (hu i j) (hw i k)) (hv i.other (d-j-k)) (hl i.other (d-j-k))]
  rfl

lemma triple_smul1 (hu : Lines u) (hw : Lines w) (hl : Lines l) (t : ℂ) :
    triple (t • u) w l = t • triple u w l := by
  funext i n d
  simp only [triple,Pi.smul_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [line_smul,conv_smul1 (hu i j) (hw i k),
    conv_smul1 (conv_summable (hu i j) (hw i k)) (hl i.other (d-j-k))]
  rfl

lemma triple_smul2 (hu : Lines u) (hw : Lines w) (hl : Lines l) (t : ℂ) :
    triple u (t • w) l = t • triple u w l := by
  funext i n d
  simp only [triple,Pi.smul_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [line_smul,conv_smul2 (hu i j) (hw i k),
    conv_smul1 (conv_summable (hu i j) (hw i k)) (hl i.other (d-j-k))]
  rfl

lemma triple_smul3 (hu : Lines u) (hw : Lines w) (hl : Lines l) (t : ℂ) :
    triple u w (t • l) = t • triple u w l := by
  funext i n d
  simp only [triple,Pi.smul_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [line_smul,conv_smul2 (conv_summable (hu i j) (hw i k)) (hl i.other (d-j-k))]
  rfl

end Tracks
end DelayedHopf
