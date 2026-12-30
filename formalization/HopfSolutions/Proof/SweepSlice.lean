module

public import HopfSolutions.Proof.SweepPropagation

/-! Unclipped transport and the requested exponential defect on every controlled initial slab. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Tracks Passage Spectral

variable {x y t s r a' b' c A B C D L M : ℝ} {I : Set ℝ} {f g ρ : ℝ → ℝ}
variable {u : ℝ → ℂ} {z v w : ℂ} {m k d : ℕ} {i : Channel} {n : ℤ}
variable {P Q H : ℕ → ℂ} {U V : ℝ → ℕ → ℂ} {u₀ v₀ w₀ : Jet}
variable {a : Data} {b : Setup} {η χ χ₀ : ℝ} {X : Space} {F : Frame}
variable {S : Set ℂ} {J W : ℂ → Jet} {T : Finset ℤ} {p : ℤ → ℝ}

open Growth
variable {ξ : ℂ}

variable {H₀ Y R K : ℝ} {u : Trajectory} {G : Trace} {E : Waves} {P₀ : DiskFlow.Pair}

abbrev coeff (a : Data) (b : Setup) (η χ : ℝ) (X : Space) (ξ : ℂ) :=
  param a η χ X ξ (bigDegree b η)

structure Construction (a : Data) (b : Setup) (η χ χ₀ B : ℝ) (X : Space) (ξ : ℂ) (F : Frame)
    (G : Trace) (J W : ℂ → Jet) : Prop where
  room : Room a b η
  tiny : η ≤ 1/8
  phase : |χ| ≤ χ₀
  time : ∀ z ∈ triangle a F.left F.right, ‖Initial.sectionTime a η (z+delta a η X ξ)‖ ≤ 2 ∧
    (Initial.sectionTime a η (z+delta a η X ξ)).re ≤ 5*a.p/4
  width : F.right-F.left ≤ span a
  init : Starts a b η F (defect a (Sweep.coeff a b η χ X ξ) J W)
    (Real.exp (-reserve a χ₀ B/η))
  sol : Run a η χ X ξ (bigDegree b η) F.left F.right 1 (b.Rstar*η) G J W

structure Slice (a : Data) (b : Setup) (η χ χ₀ B : ℝ) (X : Space) (ξ : ℂ) (F : Frame)
    (G : Trace) (J W : ℂ → Jet) (t : ℝ) : Prop extends Construction a b η χ χ₀ B X ξ F G J W where
  small : ∀ z ∈ slab a F.left F.right t, JetBound (bigDegree b η) (F.rad b η z.re) 1 (J z)

namespace Slice
variable (h : Slice a b η χ χ₀ B X ξ F G J W t)
include h

lemma solved :
    Exact a F.left F.right t (Sweep.coeff a b η χ X ξ) (start a η X ξ (bigDegree b η) G) J ∧
    Regular a F.left (Sweep.coeff a b η χ X ξ) (slab a F.left F.right t) J W :=
  h.sol.valid_slice (mul_pos h.room.Rpos h.room.ep)
    (fun _ hz => rad_lower F h.room.Rpos h.room.ep h.room.spare hz.1.2.1) h.small

lemma variation :
    Variation a b η χ χ₀ X ξ F (slab a F.left F.right t) J (defect a (Sweep.coeff a b η χ X ξ) J W) := by
  obtain ⟨_,_,hq⟩ := h.sol.size
  have he := h.solved.2
  have hs := slab_back a F.left F.right t
  have hh := h.sol.decay.mono hs.sub
  exact ⟨h.room,hs,h.phase,fun z hz => (h.time z hz.1).1,
    he.good,h.small,he.defect_good hs hq hh,fun _ hz => h.sol.short hz.1,
    fun _ hz _ hr i n d => by
      dsimp only
      rw [← linear_eq]
      exact he.defect_evolves hs hq hh hz hr i n d⟩

theorem defect_bound (hz : z ∈ slab a F.left F.right t) :
    JetBound (bigDegree b η) (F.rad b η z.re) (Real.exp (-B/η))
      (defect a (Sweep.coeff a b η χ X ξ) J W z) :=
  jet_le (h.variation.propagate (Real.exp_pos _).le h.init hz)
    (compensate h.variation.phase_nn ⟨h.room.ep,h.tiny⟩
      ((sub_le_sub hz.1.2.1 (le_refl F.left)).trans h.width))


lemma symmetry {J' W' : ℂ → Jet} (h' : Slice a b η χ χ₀ B X (conj ξ) F G J' W' t) :
    EqOn J (reflect J') (slab a F.left F.right t) := by
  obtain ⟨_,_,hq⟩ := h.sol.size
  have hc := h.solved.2.good
  have hd := h'.solved.2.good.reflect_slab
  exact Tracks.unique (slab_back ..) hq hc hd (h.solved.1.law hc)
    ((Sweep.reflection h'.solved.1).law hd)

end Slice

end Sweep
end DelayedHopf
