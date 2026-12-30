module

public import HopfSolutions.Proof.ScaledModel

/-! Time product rule for the spatial series and for both slaved third harmonics. -/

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


variable {f₀ g₀ : ℂ → Field.Series} {P₀ : ℂ → Field.Packet}

def SeriesD (f₀ : ℂ → Field.Series) (f : Field.Series) (z : ℂ) :=
  ∀ d, HasDerivAt (fun t => f₀ t d) (f d) z

def PacketD (P₀ : ℂ → Field.Packet) (P : Field.Packet) (z : ℂ) :=
  ∀ i j, SeriesD (fun t => P₀ t i j) (P i j) z

lemma SeriesD.add (hf : SeriesD f₀ f z) (hg : SeriesD g₀ g z) :
    SeriesD (fun t => f₀ t + g₀ t) (f+g) z := fun d => (hf d).add (hg d)

lemma SeriesD.const (g : Field.Series) (z : ℂ) :
    SeriesD (fun _ => g) 0 z := fun _ => hasDerivAt_const ..

lemma SeriesD.scale (hf : SeriesD f₀ f z) (t : ℂ) :
    SeriesD (fun y => t • f₀ y) (t • f) z := fun d => (hf d).const_mul _

lemma SeriesD.mul (hf : SeriesD f₀ f z) (hg : SeriesD g₀ g z) :
    SeriesD (fun t => Rebuild.times (f₀ t) (g₀ t))
      (Rebuild.times f (g₀ z) + Rebuild.times (f₀ z) g) z := by
  intro d
  rw [Pi.add_apply,Rebuild.times,Rebuild.times,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (hf j).mul (hg (d-j))

lemma SeriesD.project (hf : SeriesD f₀ f z) (m : ℕ) :
    SeriesD (fun t => Scaled.project m (f₀ t)) (Scaled.project m f) z := by
  intro d
  by_cases hd : d ≤ m
  · simp only [project_at hd]
    exact hf d
  simp only [project_above (not_le.mp hd)]
  exact hasDerivAt_const ..

lemma SeriesD.on_line {c : ℂ} {x : ℝ} (hf : SeriesD f₀ f (along z c x)) (d : ℕ) :
    HasDerivAt (fun y => f₀ (along z c y) d) (c*f d) x := (hf d).scomp _ (along_deriv ..)

def blockD (P Q : Field.Packet) (i : Channel) (j : Side) :=
  Rebuild.times (Q i j) (Rebuild.times (P i j) (P i.other j.other)) +
    Rebuild.times (P i j) (Rebuild.times (Q i j) (P i.other j.other) +
      Rebuild.times (P i j) (Q i.other j.other))

def thirdD (a : Data) (χ : ℝ) (P Q : Field.Packet) : Field.Packet :=
  fun i j => i.coeff (third a χ) • blockD P Q i j

lemma PacketD.third (h : PacketD P₀ Q z) (a : Data) (χ : ℝ) :
    PacketD (fun t => thirdP a χ (P₀ t)) (thirdD a χ (P₀ z) Q) z :=
  fun i j => ((h i j).mul ((h i j).mul (h i.other j.other))).scale _

lemma PacketD.duo (h : PacketD P₀ Q z) (k : ℤ) (i : Channel) (n : ℤ) :
    SeriesD (fun y => Scaled.duo k (P₀ y) i n) (Scaled.duo k Q i n) z := by
  have he (j : Side) : SeriesD (fun y => tone k j (P₀ y) i n) (tone k j Q i n) z := by
    by_cases hn : n = k*lane i j
    · simp only [tone,spike,ite_eq_left hn]; exact h i j
    simp only [tone,spike,ite_eq_right hn]
    exact SeriesD.const 0 z
  exact (he _).add (he _)

lemma Each.thirdD_bound (h : Each m w P B) (g : Each m w Q C) (hw : 0 ≤ w)
    (a : Data) (χ : ℝ) :
    Each m w (thirdD a χ P Q) (‖third a χ‖*(3*B^2*C)) := by
  intro i j
  rw [thirdD,pnorm_scale,coeff_abs]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (pnorm_add hw ..).trans
  let hu := prod_le hw (g i j) (h i.other j.other)
  let hv := prod_le hw (h i j) (g i.other j.other)
  exact (add_le_add (prod_le hw (g i j) (prod_le hw (h i j) (h i.other j.other)))
    (prod_le hw (h i j) ((pnorm_add hw ..).trans (add_le_add hu hv)))).trans_eq (by ring)

end Scaled
end DelayedHopf
