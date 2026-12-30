module

public import HopfSolutions.Proof.DriftSlots

/-! Control of the full convolution and of the remainder after subtracting its first variation. -/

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

open Arc

def tangent (U V : Spectrum) (x : ℝ) (p : Plane) := mul (mul e e)
  (U (p.1*x) + U (p.2*x) + V (part p*x))

lemma tri_var (hP : Window P B x) (hQ : Window Q B x) (hR : Window R B x) (hS : Window S B x)
    (hB : 0 ≤ B) (hx : x ∈ Icc (0:ℝ) 1) {p : Plane} (hp : p ∈ Arc.triangle) :
    ‖tri P P Q x p - tri R R S x p‖ ≤ 3*(B+2)^2*(2*B)*baseRate x ∧
    ‖tri P P Q x p - tri R R S x p - tangent (P-R) (Q-S) x p‖ ≤
      3*(B+4)*B*(2*B)*pow7 x := by
  obtain ⟨hu,hv,ht⟩ := coords hp
  have a := hP _ (scale_span hu hx.1)
  have b := hP _ (scale_span hv hx.1)
  have c := hQ _ (scale_span ht hx.1)
  have d := hR _ (scale_span hu hx.1)
  have f := hR _ (scale_span hv hx.1)
  have g := hS _ (scale_span ht hx.1)
  rw [tri,tri,tri_diff,tangent,map_add,map_add,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply]
  constructor
  · exact (norm_add_le_of_le (norm_add_le_of_le (one_slot b c a d hB hx)
      (one_slot d c b f hB hx)) (one_slot d f c g hB hx)).trans_eq (by ring)
  rw [add_sub_add_comm,add_sub_add_comm]
  exact (norm_add_le_of_le (norm_add_le_of_le (slot_error b c a d hB hx)
    (slot_error d c b f hB hx)) (slot_error d f c g hB hx)).trans_eq (by ring)

lemma tan_int (h : ContinuousOn P (Icc 0 1)) (k : ContinuousOn Q (Icc 0 1))
    (hx : x ∈ Icc (0:ℝ) 1) :
    Integrable (fun p : Plane => P (p.1*x)) dir ∧
    Integrable (fun p : Plane => P (p.2*x)) dir ∧
    Integrable (fun p : Plane => Q (part p*x)) dir := by
  exact ⟨dir_int (h.comp (by fun_prop) (fun _ hp => in_time hx (coords hp).1)),
    dir_int (h.comp (by fun_prop) (fun _ hp => in_time hx (coords hp).2.1)),
    dir_int (k.comp (by unfold part; fun_prop) (fun _ hp => in_time hx (coords hp).2.2))⟩

def mix (P : Spectrum) (x : ℝ) := ∫ t, P (t^2*x) ∂unit
def linear (P Q : Spectrum) (x : ℝ) :=
  mul (mul e e) (mix P x + mix P x + mix Q x)

lemma tan_eq (h : ContinuousOn P (Icc 0 1)) (k : ContinuousOn Q (Icc 0 1))
    (hx : x ∈ Icc (0:ℝ) 1) :
    Integrable (tangent P Q x) dir ∧ (∫ p, tangent P Q x p ∂dir) = linear P Q x := by
  obtain ⟨a,b,c⟩ := tan_int h k hx
  have h₁ : ContinuousOn (fun t => P (t*x)) (Icc 0 1) :=
    h.comp (by fun_prop) (fun _ ht => in_time hx ht)
  have h₂ : ContinuousOn (fun t => Q (t*x)) (Icc 0 1) :=
    k.comp (by fun_prop) (fun _ ht => in_time hx ht)
  have hab : Integrable (fun p : Plane => P (p.1*x) + P (p.2*x)) dir := a.add b
  have hi : Integrable (fun p : Plane => P (p.1*x) + P (p.2*x) + Q (part p*x)) dir := hab.add c
  refine ⟨(mul (mul e e)).integrable_comp hi,?_⟩
  unfold tangent
  rw [(mul (mul e e)).integral_comp_comm hi,integral_add hab c,
    integral_add a b,first_law h₁,second_law h₁,third_law h₂]
  rfl

end Drift
end DelayedHopf
