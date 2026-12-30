module

public import HopfSolutions.Proof.ArcOddSymbols
import Mathlib.Tactic.Module

/-! Identification of the exact odd system of the statement on the entire closed diffusion arc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w : ℂ} {x p : ℝ} {n : ℤ}

lemma tri_phase (w : ℂ) (i : Side) (x : ℝ) (p : Plane) :
    tri (odd w i) (odd w i) (odd w i.other) x p =
      (3*phase w x) • term w (hat w) i x p := by
  simp only [tri,odd,map_smul,_root_.smul_apply,Complex.ofReal_mul,term,raw,cubic]
  rw [smul_smul,smul_smul,mul_comm _ (phase w (p.1*x)),mul_comm (phase w (part p*x)),← mul_assoc,phase3]
  module

lemma odd_triple (hw : w ∈ zone) (i : Side) (hx : x ∈ Icc (0:ℝ) 1) (n : ℤ) :
    triple (odd w i) (odd w i.other) x n = 3*phase w x*mean w (hat w) i x n := by
  rw [← triple_eq (odd_cont hw i) (odd_cont hw i.other) hx]
  simp only [average3,tri_phase,integral_smul,smul_apply,mean]

lemma odd_equation (hw : w ∈ zone) (hnorm : ‖w‖ = 1) (i : Side)
    (hx : x ∈ Ioc (0:ℝ) 1) (hn : Odd n) :
    odd w i x n = channel w i*x/(3*(channel w i*x-symbol n)) *
      triple (odd w i) (odd w i.other) x n := by
  have ht : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have hd := odd_denom (unit_channel hnorm i) hx hn
  rw [odd_triple hw i ht,odd,smul_apply]
  field_simp
  linear_combination phase w x * hat_symbol hw i ht hn

lemma odd_even (hw : w ∈ zone) (i : Side) (hx : x ∈ Icc (0:ℝ) 1) (hn : Even n) :
    odd w i x n = 0 := by
  apply (odd_shape hw i hx).parity
  obtain ⟨k,hk⟩ := hn
  omega

lemma odd_system (hw : w ∈ zone) (hnorm : ‖w‖ = 1) :
    OddSystem w (odd w .plus) (odd w .minus) := by
  refine ⟨odd_cont hw _,odd_cont hw _,odd_origin hw .plus,odd_origin hw .minus,
    fun _ hx _ hn => ⟨odd_even hw _ hx hn,odd_even hw _ hx hn⟩,fun _ hx _ hn => ⟨?_,?_⟩⟩
  · simpa only [channel,Side.other,one_mul] using odd_equation hw hnorm .plus hx hn
  exact odd_equation hw hnorm .minus hx hn

lemma arc_odd (hp : |p| ≤ 1) :
    OddSystem (arc p) (odd (arc p) .plus) (odd (arc p) .minus) :=
  odd_system (arc_zone hp) (arc_norm p)

end Arc
end DelayedHopf
