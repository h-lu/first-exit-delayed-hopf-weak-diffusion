module

public import HopfSolutions.Proof.MobileSheets

/-! Assembly of the translated model under explicit bounds for the spatial and temporal radii. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Mobile

open Branch Taylor Carrier DelayedHopf.Field
variable {a : Data} {η χ χ₀ r R K B C H θ δ ε R₀ : ℝ} {t z w e : ℂ}
variable {i : Channel} {j : Side} {Y X : Space} {A : Waves} {W : Space → Factors}
variable {u v h b D : Quad} {y : ℝ} {f g : ℝ → ℂ} {n m : ℕ}
variable {L N : ℝ} {U : ℝ → Quad}

variable {p : Patch} {κ ρ σ : ℝ}
open Passage Atlas Outer
variable {J M D₀ : ℝ} {b₀ : Setup} {F₀ : Frame}
lemma shifted_disk (hi : Inputs a η X R₀ N) (hk : κ ≤ R₀/2)
    (h : N/(R₀/2)*κ ≤ C) : Disk κ C (clock a η X) := by
  apply ((hi.lift.center hi.pos hk).mono le_rfl h).congr
  intro x _
  simp [clock]

lemma gather (hs : Shape a b₀ η B (frame a b₀ η χ X)) (hρ : Size a b₀.h₀ ρ)
    (hc : |χ| ≤ χ₀) (hd : 0 < δ) (hC : 0 < C) (hD : 0 < D₀)
    (hg : |gammaShift a χ| ≤ H) (hv : ∀ i j, ‖v i j‖ ≤ L)
    (hε : η*H*(5-Real.log ρ) ≤ C/4)
    (hbox : ∀ t ∈ triangle a (frame a b₀ η χ X).left (frame a b₀ η χ X).right,
      ρ ≤ (frame a b₀ η χ X).dist a t → PairBox a η χ W X t R C D₀)
    (hin : ∀ t ∈ triangle a (frame a b₀ η χ X).left (frame a b₀ η χ X).right,
      Region a (frame a b₀ η χ X) ρ t .upper →
      Core a η χ W v X .upper t κ (δ*(frame a b₀ η χ X).dist a t)
        ((frame a b₀ η χ X).dist a t) K)
    (hi : Inputs a η X R₀ N) (hshift : Disk κ (C/4) (clock a η X))
    (h₁ : κ ≤ R) (h₂ : κ ≤ R₀) (ht₁ : δ ≤ C/4) (ht₂ : δ ≤ a.p/16)
    (h₃ : max D₀ (price a χ₀ D₀) ≤ K) (h₄ : joinCost a χ₀ N H L ρ D₀ (C/2) ≤ K) :
    Sheets a η χ W v X (frame a b₀ η χ X) ρ κ δ K := by
  have hb (t) (ht) (hr) : PairBox a η χ W X t κ C D₀ :=
    ⟨restrict_box (hbox t ht hr).1 h₁,restrict_box (hbox t ht hr).2 h₁⟩
  have hq (t w : ℂ) (hw : ‖w-t‖ ≤ δ*(frame a b₀ η χ X).dist a t) :
      Disk κ (C/2) (fun x => w+clock a η X x-t) := by
    have hw' := (hw.trans (mul_le_of_le_one_right hd.le (dist_cap ..))).trans ht₁
    apply (((disk_const κ (w-t)).add hshift).mono le_rfl (by linarith : ‖w-t‖+C/4 ≤ C/2)).congr
    intro x _
    ring
  refine sheets ?_ hin ?_
  · intro t ht hr w hw
    exact (outer_piece hc hs.pos (hs.dist_pos ht) (dist_cap ..) hD (hb t ht hr)
      hC (hq t w hw) v).mono hs.pos (hs.dist_pos ht) le_rfl h₃
  intro t ht hr hu w hw i j
  obtain ⟨_,_,hp⟩ := cone hs hρ ht hu
  have hj := match_upper hi (hb t ht hr) hp hs.pos hc hg hv hρ.pos hr (dist_cap ..)
    hC hε h₂ (hq t w hw) (hw.trans (mul_le_mul_of_nonneg_right ht₂ hp.pos.le)) i j
  exact hj.mono le_rfl (mul_le_mul_of_nonneg_right h₄ hs.pos.le)

end Mobile
end DelayedHopf
