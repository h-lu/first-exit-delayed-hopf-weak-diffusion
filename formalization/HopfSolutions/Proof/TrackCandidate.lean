module

public import HopfSolutions.Proof.TrackGlobal

/-! Common characteristic functions and variational solutions for every continuation slice. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Tracks

open Passage Cells

variable {a : Data} {x y s r k c L M C D : ℝ} {v q z : ℂ} {f g : ℂ → ℂ}
variable {i : Channel} {n : ℤ} {d m : ℕ} {u w : Jet} {U V : ℂ → Jet} {S : Set ℂ}
variable {P : Problem}
variable {η χ A E : ℝ} {X : Space} {F : Trace}
variable {b : Coeff} {K : ℝ}
variable {G H : ℂ → Jet} {t : ℝ}
variable {R W R' : ℂ → Jet} {δ J : ℝ}

structure Candidate (a : Data) (η χ : ℝ) (X : Space) (m : ℕ) (x y D r : ℝ)
    (F : Trace) (U V : ℂ → Jet) : Prop where
  size : ∃ c K, Size a x y (params a η χ X m) c K
  data : Section.DataAt a x y (entry a η X m F) (Section.speed a η χ X m F)
  solution : Built a x y (D/floorWeight r m) (params a η χ X m) (entry a η X m F) U
  decay : Smooth (triangle a x y) U
  varied : ((params a η χ X m).varied (Section.speed a η χ X m F) U).Solves a x y V

theorem candidate (ha : a.Valid) (he : 0 < η) (hn : 0 < N a η)
    (hg : Section.DataAt a x y (entry a η X m F) (Section.speed a η χ X m F))
    (hD : 0 ≤ D) (hr : 0 < r) : ∃ U V, Candidate a η χ X m x y D r F U V := by
  obtain ⟨c,K,h⟩ := sized ha he hn χ X m x y
  obtain ⟨U,hu,hs⟩ := construct_smooth h hg.good (fun _ _ => short_trunc m _) hg.decay
    (div_nonneg hD (floor_pos hr m).le)
  obtain ⟨V,hv⟩ := h.solve_variation hg.var hu.good
  exact ⟨U,V,⟨_,_,h⟩,hg,hu,hs,hv⟩

variable (h : Candidate a η χ X m x y D r F U V)
include h

lemma Candidate.valid_slice {ρ : ℝ → ℝ} (hr : 0 < r)
    (hs : ∀ z ∈ slab a x y t, r ≤ ρ z.re)
    (hw : ∀ z ∈ slab a x y t, JetBound m (ρ z.re) D (U z)) :
    Exact a x y t (params a η χ X m) (entry a η X m F) U ∧
    Regular a x (params a η χ X m) (slab a x y t) U V ∧
    EqOn U (reflect U) (slab a x y t) := by
  obtain ⟨_,_,hq⟩ := h.size
  obtain ⟨_,hg⟩ := h.data.vertical
  have hu := recovers (b := params a η χ X m) hr h.solution hs hw
  exact ⟨hu,on_slab hq hg h.solution.good hu h.varied,
    symmetry hq (h.solution.good.mono (slab_sub ..)) hu⟩

lemma Candidate.short (hz : z ∈ triangle a x y) :
    Short m (defect a (params a η χ X m) U V z) := by
  obtain ⟨_,_,hq⟩ := h.size
  exact defect_short (h.solution.short z hz)
    (varied_short hq.valid h.varied (fun z _ => speed_short a η χ X m F z) hz)

lemma Candidate.start (hz : z ∈ wall a x y) (he : 0 < η) (hd : d ≤ m) (i n) :
    defect a (params a η χ X m) U V z i n d =
      Complex.I * velocity a i n / η *
        (η * initialJet a η (Section.flow a η χ F) z X i n d -
          fastRhs a η χ X (s₀ a η+(η:ℂ)^3*z) (entry a η X m F z) i n d) := by
  rw [defect_entry,h.varied.entry hz,h.solution.start hz]
  let G := entry a η X m F
  have ht : drift (params a η χ X m) z (G z) i n d = _ :=
    plain_exact he hd χ X G z (G z) i n
  change velocity a i n * (Complex.I * truncate m (initialJet a η (Section.flow a η χ F) z X) i n d)
    - Complex.I * drift (params a η χ X m) z (G z) i n d = _
  rw [ht,truncate,ite_eq_left hd]
  unfold G
  have hn : (η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  field_simp

end Tracks
end DelayedHopf
