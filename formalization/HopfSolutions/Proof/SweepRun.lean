module

public import HopfSolutions.Proof.SweepData

/-! The clipped continuation and its variational solution at a fixed complex center. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Tracks Cells Passage Spectral Modulated
variable {a : Data} {b : Setup} {η r s c A B C D R L χ χ₀ K κ ρ Y w x y M : ℝ}
variable {X : Space} {i : Channel} {j : Side} {n : ℤ} {m k d : ℕ} {z t e ξ : ℂ}
variable {U V G H : ℂ → Jet} {F : Trace} {F₀ : Frame} {J : Jet} {S : Set ℂ}
variable {P : DiskFlow.Pair} {u : Trajectory} {A₀ : Waves} {W : Space → Factors} {v : Quad}
structure Run (a : Data) (η χ : ℝ) (X : Space) (ξ : ℂ) (m : ℕ) (x y D r : ℝ)
    (F : Trace) (U V : ℂ → Jet) : Prop where
  size : ∃ c K, Size a x y (param a η χ X ξ m) c K
  data : Section.DataAt a x y (start a η X ξ m F) (speed a η χ X ξ m F)
  solution : Built a x y (D/floorWeight r m) (param a η χ X ξ m) (start a η X ξ m F) U
  decay : Smooth (triangle a x y) U
  varied : ((param a η χ X ξ m).varied (speed a η χ X ξ m F) U).Solves a x y V

theorem run (ha : a.Valid) (he : 0 < η) (hn : 0 < N a η)
    (hg : Section.DataAt a x y (start a η X ξ m F) (speed a η χ X ξ m F))
    (hD : 0 ≤ D) (hr : 0 < r) : ∃ U V, Run a η χ X ξ m x y D r F U V := by
  obtain ⟨c,K,h⟩ := Sweep.sized ha he hn χ X ξ m x y
  obtain ⟨U,hu,hs⟩ := construct_smooth h hg.good (fun _ _ => short_trunc m _) hg.decay
    (div_nonneg hD (floor_pos hr m).le)
  obtain ⟨V,hv⟩ := h.solve_variation hg.var hu.good
  exact ⟨U,V,⟨_,_,h⟩,hg,hu,hs,hv⟩

variable (h : Run a η χ X ξ m x y D r F U V)
include h

lemma Run.valid_slice {ρ : ℝ → ℝ} (hr : 0 < r)
    (hs : ∀ z ∈ slab a x y s, r ≤ ρ z.re)
    (hw : ∀ z ∈ slab a x y s, JetBound m (ρ z.re) D (U z)) :
    Exact a x y s (param a η χ X ξ m) (start a η X ξ m F) U ∧
    Regular a x (param a η χ X ξ m) (slab a x y s) U V := by
  obtain ⟨_,_,hq⟩ := h.size
  obtain ⟨_,hg⟩ := h.data.vertical
  have hu := recovers (b := param a η χ X ξ m) hr h.solution hs hw
  exact ⟨hu,on_slab hq hg h.solution.good hu h.varied⟩

lemma Run.short (hz : z ∈ triangle a x y) :
    Short m (defect a (param a η χ X ξ m) U V z) := by
  obtain ⟨_,_,hq⟩ := h.size
  exact defect_short (h.solution.short z hz)
    (varied_short hq.valid h.varied (fun z _ => show Short m (speed a η χ X ξ m F z) by
      intro i n d hd; simp [speed,start,seed,truncate,not_le.mpr hd]) hz)

lemma Run.initial (hz : z ∈ wall a x y) (he : 0 < η) (hd : d ≤ m) (i n) :
    defect a (param a η χ X ξ m) U V z i n d =
      Complex.I * velocity a i n / η *
        (η * start a η X ξ m (Section.flow a η χ F) z i n d -
          rhs a η χ X ξ (Initial.sectionTime a η (z+delta a η X ξ)) (start a η X ξ m F z) i n d) := by
  rw [defect_entry,h.varied.entry hz,h.solution.start hz]
  let G := start a η X ξ m F
  have ht : drift (param a η χ X ξ m) z (G z) i n d = _ :=
    Sweep.plain_exact he hd χ X ξ G z (G z) i n
  change velocity a i n * (Complex.I * start a η X ξ m (Section.flow a η χ F) z i n d)
    - Complex.I * drift (param a η χ X ξ m) z (G z) i n d = _
  rw [ht]
  unfold G
  have hn : (η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  field_simp

end Sweep
end DelayedHopf
