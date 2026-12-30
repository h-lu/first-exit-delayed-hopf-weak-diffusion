module

public import HopfSolutions.Proof.FastSymbol

/-! Identification with the frozen unaliased fast equation and both endpoint conditions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Fast

open Tracks Passage Spectral
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ x y s t T A M D : ℝ}
variable {z c : ℂ} {I : Set ℝ} {i : Channel} {X : Space} {m d : ℕ} {n : ℤ}
variable {J P Q : Jet} {U V W : ℝ → Jet} {p q : ℤ → ℝ}
variable {F : System}

def terminal (η : ℝ) := L η ^ 2
def width (η : ℝ) := Real.rpow η (5/4)
def tip (a : Data) (b : Setup) (η χ : ℝ) (X : Space) := xf a b η χ (tx a η X)

def source (a : Data) (X : Space) (i : Channel) (d : ℕ) :=
  i.coeff (sourceTaylor a X d)

def coefficients (a : Data) (η χ : ℝ) (z : ℂ) (f : Channel → ℕ → ℂ) : System where
  heat := symbol a η
  shift := fun t i n => Emission.drift₀ a η (z+η*t) i n + symbol a η i n
  first := fun i n => (η:ℂ)*Growth.dx a η i n
  second := fun i _ => (η:ℂ)*diffusion a η i
  factor := fun i => -i.coeff (beta χ)
  feed := fun i n d => if n = 0 then (η:ℂ)^2*f i d else 0

def actual (a : Data) (b : Setup) (η χ : ℝ) (X : Space) :=
  coefficients a η χ (tip a b η χ X) (source a X)

lemma actual_rhs (a b η χ X t) (P : Jet) (i n d) :
    let F := actual a b η χ X
    (-F.heat i n) * P i n d + F.load t P i n d =
      fastRhs a η χ X (↑(slow a η (tip a b η χ X) + eps η*t) : ℂ) P i n d := by
  simp only [actual,coefficients,System.load,System.lin,System.react,spatial,gradient,
    Growth.dx,diffusion,source,fastRhs,Emission.drift₀,Initial.sectionTime,slow,eps,
    Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_mul,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

lemma mixed_iff :
    Mixed a b η χ X P B U ↔
    (∀ t ∈ Icc 0 (terminal η), JetBound (smallDegree η) (width η) (B*√η) (U t)) ∧
    (actual a b η χ X).Solves (smallDegree η) (terminal η) P U := by
  unfold Mixed System.Solves Evolution
  dsimp only [terminal,width,tip]
  apply and_congr_right
  intro _
  refine forall_congr' fun i => forall_congr' fun n => forall_congr' fun d =>
    forall_congr' fun _ => and_congr ?_ ?_
  · by_cases hn : n = 0 <;> simp [start,datum,hn]
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  rw [actual_rhs]
  rfl

lemma width_pos (he : 0 < η) : 0 < width η := Real.rpow_pos_of_pos he _

lemma mixed_path (he : 0 < η) (hu : Mixed a b η χ X P B U) :
    Path (Icc 0 (terminal η)) (smallDegree η) (width η) (B*√η) U := by
  obtain ⟨hb,hf⟩ := mixed_iff.mp hu
  have hc (t) (ht : t ∈ Icc 0 (terminal η)) := budget_of (width_pos he).le (hb t ht)
  refine ⟨fun i n d => ?_,hc⟩
  by_cases hd : d ≤ smallDegree η
  · exact fun t ht => ((hf i n d hd).2 t ht).continuousWithinAt
  exact continuousOn_const.congr fun t ht => (hc t ht).cut i n d (not_le.mp hd)

end Fast
end DelayedHopf
