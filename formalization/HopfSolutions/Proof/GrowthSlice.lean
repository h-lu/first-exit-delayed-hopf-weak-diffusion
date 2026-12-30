module

public import HopfSolutions.Proof.GrowthPropagation

/-! A common solution on all initial slices. Its defect has the requested precision everywhere the unscaled norm stays at most one. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Growth

open Tracks Passage Spectral

variable {x y t s r a' b' c A B C D L M : ℝ} {I : Set ℝ} {f g ρ : ℝ → ℝ}
variable {u : ℝ → ℂ} {z v w : ℂ} {m k d : ℕ} {i : Channel} {n : ℤ}
variable {P Q H : ℕ → ℂ} {U V : ℝ → ℕ → ℂ} {u₀ v₀ w₀ : Jet}
variable {a : Data} {b : Setup} {η χ χ₀ : ℝ} {X : Space} {F : Frame}
variable {S : Set ℂ} {J W : ℂ → Jet} {T : Finset ℤ} {p : ℤ → ℝ}
variable {H₀ Y R K : ℝ} {u : Trajectory} {G : Trace} {E : Waves} {P₀ : DiskFlow.Pair}

abbrev coeff (a : Data) (b : Setup) (η χ : ℝ) (X : Space) :=
  params a η χ X (bigDegree b η)

structure Construction (a : Data) (b : Setup) (η χ χ₀ B : ℝ) (X : Space) (F : Frame)
    (G : Trace) (J W : ℂ → Jet) : Prop where
  room : Room a b η
  tiny : η ≤ 1/8
  phase : |χ| ≤ χ₀
  time : ∀ z ∈ triangle a F.left F.right, ‖Initial.sectionTime a η z‖ ≤ 2 ∧
    (Initial.sectionTime a η z).re ≤ 5*a.p/4
  width : F.right-F.left ≤ span a
  init : Starts a b η F (defect a (coeff a b η χ X) J W)
    (Real.exp (-reserve a χ₀ B/η))
  sol : Candidate a η χ X (bigDegree b η) F.left F.right 1 (b.Rstar*η) G J W

structure Slice (a : Data) (b : Setup) (η χ χ₀ B : ℝ) (X : Space) (F : Frame)
    (G : Trace) (J W : ℂ → Jet) (t : ℝ) : Prop extends Construction a b η χ χ₀ B X F G J W where
  small : ∀ z ∈ slab a F.left F.right t, JetBound (bigDegree b η) (F.rad b η z.re) 1 (J z)

namespace Slice
variable (h : Slice a b η χ χ₀ B X F G J W t)
include h

lemma solved :
    Exact a F.left F.right t (coeff a b η χ X) (entry a η X (bigDegree b η) G) J ∧
    Regular a F.left (coeff a b η χ X) (slab a F.left F.right t) J W ∧
    EqOn J (reflect J) (slab a F.left F.right t) :=
  h.sol.valid_slice (mul_pos h.room.Rpos h.room.ep)
    (fun _ hz => rad_lower F h.room.Rpos h.room.ep h.room.spare hz.1.2.1) h.small

lemma variation :
    Variation a b η χ χ₀ X F (slab a F.left F.right t) J (defect a (coeff a b η χ X) J W) := by
  obtain ⟨_,_,hq⟩ := h.sol.size
  have he := h.solved.2.1
  have hs := slab_back a F.left F.right t
  have hh := h.sol.decay.mono hs.sub
  exact ⟨h.room,hs,h.phase,fun z hz => (h.time z hz.1).1,
    he.good,h.small,he.defect_good hs hq hh,fun _ hz => h.sol.short hz.1,
    fun _ hz _ hr => he.defect_evolves hs hq hh hz hr⟩

theorem defect_bound (hz : z ∈ slab a F.left F.right t) :
    JetBound (bigDegree b η) (F.rad b η z.re) (Real.exp (-B/η))
      (defect a (coeff a b η χ X) J W z) :=
  jet_le (h.variation.propagate (Real.exp_pos _).le h.init hz)
    (compensate h.variation.phase_nn ⟨h.room.ep,h.tiny⟩
      ((sub_le_sub hz.1.2.1 (le_refl F.left)).trans h.width))

lemma finish (ht : t = F.right) (ho : F.left < F.right)
    (hg : SectionOf a η u F.left (a.p*(F.right-F.left)) G) :
    TransportOn a b η χ X u F.left F.right (F.rad b η) G J ∧ SmallDefect a b η B F J := by
  subst t
  have hh := h.solved.2.1
  rw [slab_full] at hh
  obtain ⟨_,_,hq⟩ := h.sol.size
  exact ⟨transport h.room.valid h.room.ep ho hg hh.good
    ⟨1,zero_lt_one,fun z hz => h.small z ⟨hz,hz.2.1⟩⟩ h.solved.1,
    small_defect hq h.solved.1 hh (fun z hz => h.defect_bound ⟨hz,hz.2.1⟩)⟩
end Slice

end Growth
end DelayedHopf
