module

public import HopfSolutions.Proof.FastBackward

/-! The even response to an odd path has only the projected datum and the bounded terminal forcing. -/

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

variable {f : Channel → ℕ → ℂ}

lemma odd_load (F : System) (P : Jet) (t i n d) (hn : Even n) :
    F.load t (oddPart P) i n d = F.feed i n d := by
  simp [System.load,System.lin,System.react,spatial,gradient,odd_vanish hn,cubic_vanish hn]

lemma seed (a η χ z f P) (U : ℝ → Jet) (m T t) :
    let G := coefficients a η χ z f
    evenPart (G.step m T P (fun s => oddPart (U s)) t) =
      propagate m T G.heat (evenPart P) (fun _ => G.feed) t := by
  funext i n d
  by_cases hn : Even n
  · simp only [System.step,propagate,evenPart,ite_eq_left hn,truncate,Pi.add_apply,
      homogeneous,datum,response,odd_load _ _ _ _ _ _ hn]
  have hv : n ≠ 0 := by rintro rfl; simp at hn
  simp [propagate,evenPart,hn,truncate,homogeneous,datum,response,coefficients,hv]

lemma feed_cost (ha : a.Valid) (hr : 0 ≤ r) (ht : t ∈ Icc 0 T)
    (hf : ∀ i, pnorm m r (f i) ≤ H) (η χ z) :
    let G := coefficients a η χ z f
    Control m r freq (response T G.heat (fun _ => G.feed) t) (η^2*H/a.p) := by
  apply cost_single hr
  · intro i
    apply backward_drive (f := fun _ => (η:ℂ)^2 • f i) hr (symbol_re_zero ..) ha.p_pos ht.2
      (fun _ => continuousOn_const)
    intro s _
    rw [pnorm_scale,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact mul_le_mul_of_nonneg_left (hf i) (sq_nonneg _)
  intro i n d hn
  simp [response,coefficients,hn]

lemma seed_budget (ha : a.Valid) (hh : Late.normal a η) (hr : 0 ≤ r) (ht : t ∈ Icc 0 T)
    (hf : ∀ i, pnorm m r (f i) ≤ H) (hp : Budget m r (η^2*A) (evenPart P))
    (χ z) (U : ℝ → Jet) :
    let G := coefficients a η χ z f
    Budget m r (η^2*(A+H/a.p)) (evenPart (G.step m T P (fun s => oddPart (U s)) t)) := by
  dsimp only
  rw [seed,mul_add,← mul_div_assoc]
  exact cut_control hr (add_control hr freq_one ((heat_symbol ha hh).initial_control hr ht hp.bound)
    (feed_cost ha hr ht hf η χ z))

end Fast
end DelayedHopf
