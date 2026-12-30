module

public import HopfSolutions.Proof.ArcCubic

/-! Quadratic remainder estimates before averaging over the simplex. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Arc


variable {w : ℂ} {u : State} {p : Plane} {r : ℝ}

lemma pairs_nn (hp : p ∈ triangle) : 0 ≤ pairs p := by
  obtain ⟨hx,hy,hz⟩ := hp
  unfold pairs
  positivity

lemma squares_nn (p : Plane) : 0 ≤ squares p := by unfold squares; positivity

lemma product_bound (hp : p ∈ triangle) (hr : Small r) :
    p.1*p.2*part p*r ≤ 1.0001/3 * pairs p := by
  obtain ⟨hx,hy,hz⟩ := coords hp
  apply le_trans _ (show pairs p/3*1.0001 ≤ 1.0001/3*pairs p by exact le_of_eq (by ring))
  have h : p.1*p.2*part p ≤ pairs p/3 := by
    unfold pairs
    nlinarith only [mul_le_of_le_one_right (mul_nonneg hx.1 hy.1) hz.2,
      mul_le_of_le_one_right (mul_nonneg hx.1 hz.1) hy.2,
      mul_le_of_le_one_right (mul_nonneg hy.1 hz.1) hx.2]
  exact mul_le_mul h hr.2.le hr.1 (div_nonneg (pairs_nn hp) (by norm_num))

lemma nonlinear_rate (h : Ball w u) (hw : w ∈ zone) (i : Side)
    (hp : p ∈ triangle) (hr : Small r) :
    Rate r (fun z => nonlinear u i z p) (0.048*pairs p*r^2) (0.131*pairs p*r) := by
  obtain ⟨hx,hy,hz⟩ := coords hp
  have a := h.pre_delta hw i hr hx
  have b := h.pre_delta hw i hr hy
  have c := h.pre_delta hw i.other hr hz
  have d := Rate.constant e r
  rw [e_norm] at d
  have ab := a.conv b hr.1
  have ac := a.conv c hr.1
  have bc := b.conv c hr.1
  apply ((((ab.conv d hr.1).add (ac.conv d hr.1)).add (bc.conv d hr.1)).add
    (ab.conv c hr.1)).mono
  · simp only [pairs]
    have hu := mul_le_mul_of_nonneg_right (product_bound hp hr) (sq_nonneg r)
    have hv := mul_nonneg (pairs_nn hp) (sq_nonneg r)
    unfold pairs at hu hv
    linarith only [hu,hv]
  simp only [pairs]
  have hu := mul_le_mul_of_nonneg_right (product_bound hp hr) hr.1
  have hv := mul_nonneg (pairs_nn hp) hr.1
  unfold pairs at hu hv
  linarith only [hu,hv]

def major (L : Test) (p : Plane) := (linConst L*squares p+0.048*pairs p)/3
def majorD (L : Test) (p : Plane) := (2*linConst L*squares p+0.131*pairs p)/3

lemma rest3_rate (h : Ball w u) (hw : w ∈ zone) (L : Test) (i : Side)
    (hp : p ∈ triangle) (hr : Small r) :
    Rate r (fun z => L.T (rest3 w u i z p)) (major L p*r^2) (majorD L p*r) := by
  obtain ⟨hx,hy,hz⟩ := coords hp
  have a := h.pre_linear L i hr hx
  have b := h.pre_linear L i hr hy
  have c := h.pre_linear L i.other hr hz
  have d := (nonlinear_rate h hw i hp hr).proj L
  have ht := (((a.add b).add c).add d).scale (1/3:ℂ)
  rw [norm_div,norm_one,Complex.norm_ofNat] at ht
  apply (ht.mono (a := major L p*r^2) (b := majorD L p*r) ?_ ?_).congr
  · intros
    simp only [rest3,map_smul,map_add]
  · unfold major squares
    exact le_of_eq (by ring)
  unfold majorD squares
  exact le_of_eq (by ring)

end Arc
end DelayedHopf
