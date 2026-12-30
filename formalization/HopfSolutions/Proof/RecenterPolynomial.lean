module

public import HopfSolutions.Proof.RecenterSum

/-! The formal displacement derivative and the single boundary row lost to truncation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Recenter

open Tracks Spectral Passage Growth Dependence
variable {a : Data} {b : Setup} {η χ χ₀ δ γ ε A B C D K M L H R r s t x y k : ℝ}
variable {ξ z w c : ℂ} {m d j : ℕ} {i : Channel} {n : ℤ} {X : Space} {F : Frame}
variable {P Q J V : Jet} {U W : ℂ → Jet} {I : Set ℝ} {S : Set ℂ} {G : Trace}
variable {p q l : ℕ → ℤ → ℂ} {f g : ℕ → ℂ}

def dy (P : Jet) : Jet := fun i n => gradient (P i n)

lemma dy_line (P : Jet) (i) : line (dy P) i = ds (line P i) := rfl

lemma dy_lines (h : Lines P) : Lines (dy P) := fun i => ds_sum (h i)

lemma dy_cubic (h : Lines P) : dy (cubic P) = tangent P (dy P) := by
  have hh := dy_lines h
  have he (i) : line (dy (cubic P)) i = line (tangent P (dy P)) i := by
    rw [dy_line,Tracks.cubic_eq,line_triple h h h,ds_product (h i) (product_summed (h i) (h i.other)),
      ds_product (h i) (h i.other),product_add (h i) (product_summed (ds_sum (h i)) (h i.other))
        (product_summed (h i) (ds_sum (h i.other)))]
    change _ = line (Tracks.triple (dy P) P P) i + line (Tracks.triple P (dy P) P) i +
      line (Tracks.triple P P (dy P)) i
    rw [line_triple hh h h,line_triple h hh h,line_triple h h hh,dy_line,dy_line,← add_assoc]
  funext i n d
  exact congrFun (congrFun (he i) d) n

def edge (m : ℕ) (P : Jet) : Jet := fun i n d => if d = m then dy P i n d else 0

lemma truncate_dy (m : ℕ) (P : Jet) :
    truncate m (dy P) - dy (truncate m P) = edge m P := by
  funext i n d
  simp only [Pi.sub_apply,edge,dy,gradient,truncate]
  split_ifs <;> first | omega | simp | rfl

lemma dy_short (hp : Short m P) : Short m (dy P) := by
  intro i n d hd
  simp [dy,gradient,hp i n (d+1) (by omega)]

end Recenter
end DelayedHopf
