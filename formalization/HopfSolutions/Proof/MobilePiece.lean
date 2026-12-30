module

public import HopfSolutions.Proof.MobileBudget

/-! Field and defect bounds for all real centers on a disk in translated time. -/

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
lemma clock_conj (a : Data) (η : ℝ) (X : Space) (x : ℝ) :
    conj (clock a η X x) = clock a η X x := by simp [clock]

lemma offset_ref (a : Data) (η χ : ℝ) (X : Space) (t : ℂ) (x : ℝ) (p : Patch) :
    distance a η χ (X+(x:Space)) (t+clock a η X x) p = distance a η χ X t p := by
  cases p
  · rfl
  · exact offset_eq .. 
  simp only [distance,map_add,clock_conj]
  exact congrArg conj (offset_eq ..)

structure Piece (a : Data) (η χ : ℝ) (W : Space → Factors) (v : Quad)
    (X : Space) (p : Patch) (t : ℂ) (R r K : ℝ) : Prop where
  domain : ∀ x : ℝ, |x| ≤ R → modelDomain a η χ (X+(x:Space)) (t+clock a η X x) p
  size : ∀ i j, Disk R (K/Real.sqrt r) (fun x => model a η χ W v (X+(x:Space)) (t+clock a η X x) p i j)
  residual : ∀ i j, Disk R (K*η/r^2/Real.sqrt r * weight η r)
    (fun x => rest a η χ W v (X+(x:Space)) (t+clock a η X x) p i j)

lemma Piece.flip (h : Piece a η χ W v X .upper (conj t) R r K) :
    Piece a η χ W v X .lower t R r K := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    simpa only [modelDomain,map_add,clock_conj] using h.domain x hx
  · intro i j
    apply (h.size i.other j).mirror.congr
    intro x _
    simp only [model,map_add,clock_conj]
  intro i j
  apply (h.residual i.other j).mirror.congr
  intro x _
  simp only [rest_lower,map_add,clock_conj]
  rfl


lemma upper_piece (q : Upper a η χ χ₀ K R B C H δ θ r A W X z t)
    (hL : 0 < L) (hv : ∀ i j, ‖correctorVector a χ i j‖ ≤ L)
    (hN : 0 < N) (hc : Control a χ₀ N) :
    Piece a η χ W (correctorVector a χ) X .upper t R r (capacity a χ₀ K B C H L N) :=
  ⟨fun _ hy => q.in_domain hy,upper_bound q hL hv N,residual_bound q hN hc L⟩

end Mobile
end DelayedHopf
