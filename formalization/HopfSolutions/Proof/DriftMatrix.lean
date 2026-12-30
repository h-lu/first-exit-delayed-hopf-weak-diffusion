module

public import HopfSolutions.Proof.DriftCells

/-! Diagonalization of the four fundamental equations and recovery of the common slope. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Drift

open Bromwich
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x y v t s r α ν B C D L K : ℝ} {w b c z : ℂ} {n : ℤ}
variable {P Q R S : Spectrum} {f g : ℝ → ℂ} {F G : ℝ → E}

def row (a b c d : ℝ → ℂ) (x : ℝ) :=
  3*a x - (4*mean a x + 2*mean b x + 2*mean c x + mean d x)

def Slope (a : ℝ → ℂ) (z : ℂ) := Err (fun x => a x-z*x)

lemma matrix {a b c d : ℝ → ℂ}
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (hc : ContinuousOn c (Icc 0 1)) (hd : ContinuousOn d (Icc 0 1))
    (a₀ : a 0 = 0) (b₀ : b 0 = 0) (c₀ : c 0 = 0) (d₀ : d 0 = 0)
    (h₁ : Err (row a b c d)) (h₂ : Err (row b a d c))
    (h₃ : Err (row c d a b)) (h₄ : Err (row d c b a)) :
    ∃ z : ℂ, Slope a z ∧ Slope b z ∧ Slope c z ∧ Slope d z := by
  have e0 : Err (res 3 (fun x => (a x+b x)+(c x+d x))) := by
    refine ((((h₁.add h₂).add (h₃.add h₄)).mul (1/3))).congr ?_
    filter_upwards [small] with x hx
    have hx' := Ioo_subset_Icc_self hx
    rw [res,mean_add (f := fun t => a t+b t) (g := fun t => c t+d t) (ha.add hb) (hc.add hd) hx',mean_add ha hb hx',mean_add hc hd hx']
    simp only [row]
    push_cast
    ring
  obtain ⟨z,k₀⟩ := scalar_free ((ha.add hb).add (hc.add hd)) e0
  have e1 : Err (res 1 (fun x => (a x+b x)-(c x+d x))) := by
    refine ((((h₁.add h₂).sub (h₃.add h₄)).mul (1/3))).congr ?_
    filter_upwards [small] with x hx
    have hx' := Ioo_subset_Icc_self hx
    rw [res,mean_sub (f := fun t => a t+b t) (g := fun t => c t+d t) (ha.add hb) (hc.add hd) hx',mean_add ha hb hx',mean_add hc hd hx']
    simp only [row]
    push_cast
    ring
  have k1 := scalar_stable ((ha.add hb).sub (hc.add hd)) (by simp [a₀,b₀,c₀,d₀]) (by norm_num) e1
  have e2 : Err (res 1 (fun x => (a x-b x)+(c x-d x))) := by
    refine ((((h₁.sub h₂).add (h₃.sub h₄)).mul (1/3))).congr ?_
    filter_upwards [small] with x hx
    have hx' := Ioo_subset_Icc_self hx
    rw [res,mean_add (f := fun t => a t-b t) (g := fun t => c t-d t) (ha.sub hb) (hc.sub hd) hx',mean_sub ha hb hx',mean_sub hc hd hx']
    simp only [row]
    push_cast
    ring
  have k2 := scalar_stable ((ha.sub hb).add (hc.sub hd)) (by simp [a₀,b₀,c₀,d₀]) (by norm_num) e2
  have e3 : Err (res (1/3) (fun x => (a x-b x)-(c x-d x))) := by
    refine ((((h₁.sub h₂).sub (h₃.sub h₄)).mul (1/3))).congr ?_
    filter_upwards [small] with x hx
    have hx' := Ioo_subset_Icc_self hx
    rw [res,mean_sub (f := fun t => a t-b t) (g := fun t => c t-d t) (ha.sub hb) (hc.sub hd) hx',mean_sub ha hb hx',mean_sub hc hd hx']
    simp only [row]
    push_cast
    ring
  have k3 := scalar_stable ((ha.sub hb).sub (hc.sub hd)) (by simp [a₀,b₀,c₀,d₀]) (by norm_num) e3
  refine ⟨z/4,?_,?_,?_,?_⟩
  · refine (((k₀.add k1).add (k2.add k3)).mul (1/4)).congr ?_
    exact Eventually.of_forall fun _ => by simp only [Pi.add_apply,Pi.sub_apply]; ring
  · refine (((k₀.add k1).sub (k2.add k3)).mul (1/4)).congr ?_
    exact Eventually.of_forall fun _ => by simp only [Pi.add_apply,Pi.sub_apply]; ring
  · refine (((k₀.sub k1).add (k2.sub k3)).mul (1/4)).congr ?_
    exact Eventually.of_forall fun _ => by simp only [Pi.add_apply,Pi.sub_apply]; ring
  · refine (((k₀.sub k1).sub (k2.sub k3)).mul (1/4)).congr ?_
    exact Eventually.of_forall fun _ => by simp only [Pi.add_apply,Pi.sub_apply]; ring

end Drift
end DelayedHopf
