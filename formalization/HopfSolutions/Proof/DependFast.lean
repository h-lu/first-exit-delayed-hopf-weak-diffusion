module

public import HopfSolutions.Proof.DependResponse

/-! Analytic coefficients and convergence of the mixed fast-time solutions in the displacement disk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Dependence

open Tracks Cells Passage Metric
variable {a : Data} {b : Setup} {x y s t r k c L M C D A B K R T η χ : ℝ}
variable {z w ξ : ℂ} {i : Channel} {n : ℤ} {d m : ℕ} {u v : Jet} {S : Set ℂ}
variable {U V G : ℂ → Jet} {f g : ℂ → ℤ → ℂ}

open Fast
open DelayedHopf.Growth hiding amp part
variable {P : ℂ → Jet} {W : ℂ → ℝ → Jet} {H : ℝ}
variable {Z : ℂ → ℂ} {b₀ : ℂ → Channel → ℕ → ℂ}

local notation "ℱ" z:max => (coefficients a η χ (Z z) (b₀ z))

lemma fast_load (hZ : DifferentiableOn ℂ Z S)
    (hb : ∀ i d, DifferentiableOn ℂ (fun z => b₀ z i d) S)
    (ho : IsOpen S) (hr : 0 < r) (hu : Hol S U) (hw : ∀ z ∈ S, Budget m r A (U z))
    (t : ℝ) :
    Hol S (fun z => (ℱ z).load t (U z)) := by
  intro i n d
  have hf : DifferentiableOn ℂ (fun z => (ℱ z).feed i n d) S := by
    simp only [coefficients]
    split_ifs
    · exact (hb i d).const_mul _
    exact differentiableOn_const _
  have hd : DifferentiableOn ℂ (fun z => (ℱ z).shift t i n) S := by
    simp only [coefficients,Emission.drift₀,Initial.sectionTime]
    fun_prop
  have hc := hu.fast ho hr hw
  simp only [System.load,System.lin,spatial,gradient,System.react,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact (((hd.mul (hu i n d) |>.add
    (((hu i n (d+1)).const_mul _ |>.const_mul _).add
      (((hu i n (d+1+1)).const_mul _ |>.const_mul _).const_mul _)))).add
    ((hc i n d).const_mul _)).add hf

lemma fast_solution (hZ : DifferentiableOn ℂ Z S)
    (hb : ∀ i d, DifferentiableOn ℂ (fun z => b₀ z i d) S)
    (ho : IsOpen S) (hr : 0 < r) (hp : Hol S P)
    (hs : ∀ z ∈ S, Small (ℱ z) m r T K C M H A (P z)) (ht : t ∈ Icc 0 T) :
    Hol S (fun z => (ℱ z).solution m T (P z) t) := by
  let Q (j : ℕ) (z : ℂ) := (ℱ z).iter m T (P z) j
  have hj (j : ℕ) (s : ℝ) (hu : s ∈ Icc 0 T) : Hol S (fun z => Q j z s) := by
    induction j generalizing s with
    | zero => exact fun _ _ _ => differentiableOn_const _
    | succ j ih =>
      have hv := fun z hz => (hs z hz).iter j
      simp only [Q,System.succ,System.step]
      exact propagation (p := Fast.symbol a η) (W := fun z t => (ℱ z).load t (Q j z t))
        (B := C*A+M*A^3+H) ho hu hr hp
        (fun z hz => System.load_cont (hs z hz).cont hr (hv z hz))
        (fun z hz t ht => (hs z hz).load ((hv z hz).budget t ht) ht)
        (fun t ht => fast_load hZ hb ho hr (ih t ht) (fun z hz => (hv z hz).budget t ht) t)
  intro i n d
  exact limit (F := fun j z => Q j z t i n d) ho (fun j => hj j t ht i n d)
    (fun j z hz => (((hs z hz).iter j).budget t ht).point hr i n d)
    (fun z hz => ((hs z hz).uniform i n d).tendsto_at ht)

end Dependence
end DelayedHopf
