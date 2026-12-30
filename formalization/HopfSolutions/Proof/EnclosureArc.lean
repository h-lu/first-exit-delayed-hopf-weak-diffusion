module

public import HopfSolutions.Proof.EnclosureCrossing

/-! Initial and terminal disks, and uniformity in the diffusion parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Enclosure

open Arc EvenFlow


def point (z : ℂ) : Disc := ⟨z,0⟩
def origin : Frame :=
  ⟨⟨point 1,point 0,point 0,point 0⟩,point (-(2/3)),⟨0,0,0,0,0,0⟩⟩

lemma initial {w : ℂ} {a : Fields} (s : Model w a) : Reach w a 0 origin := by
  refine ⟨by simp [Past],⟨⟨?_,?_,?_,?_⟩,?_,⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩⟩⟩ <;>
    norm_num [origin,point,In,Q,prim,start,atom_apply,second_apply,s.y_zero,init]

def Stops (P : Disc) := ∀ {w : ℂ} {a : Fields}, Model w a → In w⁻¹ P → (a 1).1.re < -(2/25)

lemma finish {P : Disc} {K : Frame} (t : Pass P 0 origin 1 K)
    (hk : K.y.c.re + K.y.r < -(2/25)) : Stops P := by
  intro w a s hp
  have hy := (t s hp (initial s)).2.y
  have hm := (Complex.re_le_norm _).trans hy
  rw [Complex.sub_re] at hm
  linarith only [hk,hm]

open Complex

lemma lower {l p : ℝ} (hl : 0 ≤ l) (hp : l ≤ p) :
    ‖(l:ℂ)-I‖ ≤ ‖(p:ℂ)-I‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq]
  simp only [normSq_apply,sub_re,sub_im,ofReal_re,ofReal_im,I_re,I_im]
  nlinarith

lemma inv_diff {l p q : ℝ} (hl : 0 ≤ l) (hp : l ≤ p) (hq : l ≤ q) :
    ‖(arc p)⁻¹ - (arc q)⁻¹‖ ≤ 2*|p-q| / (1+l^2) := by
  have ne (p : ℝ) : (p:ℂ)-I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  rw [arc,arc,inv_div,inv_div,div_sub_div _ _ (ne p) (ne q),
    show ((p:ℂ)+I)*(q-I)-((p:ℂ)-I)*(q+I) = -(2*I*((p-q:ℝ):ℂ)) by push_cast; ring,
    norm_div,norm_neg,norm_mul,norm_mul,Complex.norm_ofNat,norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,norm_mul]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [show 1+l^2 = ‖(l:ℂ)-I‖*‖(l:ℂ)-I‖ by
    rw [← sq,← normSq_eq_norm_sq]; simp [normSq_apply]; ring]
  exact mul_le_mul (lower hl hp) (lower hl hq) (norm_nonneg _) (norm_nonneg _)

def Holds (l h : ℝ) :=
  ∀ p ∈ Icc l h, p ∈ Span → (Limit 1 0 (arc p)).re < -(2/25)

lemma covers_param {l h : ℝ} {P : Disc} (hl : 0 ≤ l) (hh : l ≤ h)
    (hd : (h-l)/(1+l^2)+‖(arc ((l+h)/2))⁻¹-P.c‖ ≤ P.r)
    (ht : Stops P) : Holds l h := by
  intro p hp hm
  have ha : |p| ≤ 1 := by rw [abs_of_nonneg hm.1]; exact hm.2
  apply ht (a := sol 1 0 (arc p)) (w := arc p)
    ⟨sol_fixed (arc_zone ha) 1 0,arc_norm p,arc_left ha⟩
  apply le_trans _ hd
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((arc ((l+h)/2))⁻¹) _).trans
  apply add_le_add _ le_rfl
  apply (inv_diff hl hp.1 (show l ≤ (l+h)/2 by linarith)).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show 2*|p-(l+h)/2| = |2*(p-(l+h)/2)| by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]]
  exact abs_le.mpr ⟨by linarith only [hp.1],by linarith only [hp.2]⟩

lemma Holds.join {l m h : ℝ} (a : Holds l m) (b : Holds m h) : Holds l h := by
  intro p hp hm
  rcases le_total p m with he|he
  · exact a p ⟨hp.1,he⟩ hm
  exact b p ⟨he,hp.2⟩ hm

end Enclosure
end DelayedHopf
