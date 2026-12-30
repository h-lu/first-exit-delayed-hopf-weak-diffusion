module

public import HopfSolutions.Proof.MobileMatch

/-! Comparison patches with a fixed center radius and time neighborhoods proportional to distance. -/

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
def Fit (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad)
    (X : Space) (p : Patch) (t : ℂ) (R σ K : ℝ) :=
  ∀ w : ℂ, ‖w-t‖ ≤ σ → ∀ i j, Disk R (K*η) (fun x => model a η χ W v (X+(x:Space)) (w+clock a η X x) p i j -
    model a η χ W v (X+(x:Space)) (w+clock a η X x) .outer i j)

structure Sheets (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad)
    (X : Space) (F : Frame) (ρ R δ K : ℝ) : Prop where
  outer : ∀ t ∈ triangle a F.left F.right, ρ ≤ F.dist a t →
    ∀ w : ℂ, ‖w-t‖ ≤ δ*F.dist a t → Piece a η χ W v X .outer w R (F.dist a t) K
  inner : ∀ t ∈ triangle a F.left F.right, ∀ p, p ≠ .outer → Region a F ρ t p →
    Core a η χ W v X p t R (δ*F.dist a t) (F.dist a t) K
  transition : ∀ t ∈ triangle a F.left F.right, ρ ≤ F.dist a t →
    ∀ p, p ≠ .outer → Region a F ρ t p → Fit a η χ W v X p t R (δ*F.dist a t) K

lemma Fit.flip (h : Fit a η χ W v X .upper (conj t) R σ K) :
    Fit a η χ W v X .lower t R σ K := by
  intro w hw i j
  apply (h (conj w) (by rwa [← map_sub,Complex.norm_conj]) i.other j).mirror.congr
  intro x _
  simp only [model,map_sub,map_add,clock_conj]
  rw [← clock_conj a η X x,← map_add,extended_flip,starRingEnd_self_apply,clock_conj]

lemma Sheets.patch (h : Sheets a η χ W v X F₀ ρ R δ K)
    (ht : t ∈ triangle a F₀.left F₀.right) (hp : Region a F₀ ρ t p) :
    ∀ w : ℂ, ‖w-t‖ ≤ δ*F₀.dist a t → Piece a η χ W v X p w R (F₀.dist a t) K := by
  by_cases he : p = .outer
  · subst p; exact h.outer t ht hp
  exact (h.inner t ht p he hp).localData

lemma sheets (hout : ∀ t ∈ triangle a F₀.left F₀.right, ρ ≤ F₀.dist a t →
      ∀ w : ℂ, ‖w-t‖ ≤ δ*F₀.dist a t → Piece a η χ W v X .outer w R (F₀.dist a t) K)
    (hin : ∀ t ∈ triangle a F₀.left F₀.right, Region a F₀ ρ t .upper →
      Core a η χ W v X .upper t R (δ*F₀.dist a t) (F₀.dist a t) K)
    (hj : ∀ t ∈ triangle a F₀.left F₀.right, ρ ≤ F₀.dist a t → Region a F₀ ρ t .upper →
      Fit a η χ W v X .upper t R (δ*F₀.dist a t) K) : Sheets a η χ W v X F₀ ρ R δ K := by
  refine ⟨hout,?_,?_⟩
  · rintro t ht (_|_|_) hp hu
    · contradiction
    · exact hin _ ht hu
    have he := (hin _ (mirror ht) hu).flip
    rwa [dist_conj] at he
  rintro t ht hr (_|_|_) hp hu
  · contradiction
  · exact hj _ ht hr hu
  have he := (hj _ (mirror ht) (by rwa [dist_conj]) hu).flip
  rwa [dist_conj] at he

end Mobile
end DelayedHopf
