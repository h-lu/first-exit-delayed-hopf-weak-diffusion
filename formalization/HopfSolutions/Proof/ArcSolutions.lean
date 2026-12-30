module

public import HopfSolutions.Proof.EvenUnique

/-! Identification of the selected responses and their exact linearity on the closed arc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


variable {w h k z : ℂ} {A C U V : Spectrum} {p : ℝ}

def LeftLimit (U : Spectrum) (z : ℂ) :=
  Tendsto (fun x : ℝ => (rho x:ℂ)*U x 0) (𝓝[<] (1:ℝ)) (𝓝 z)

lemma System.left (s : System w h k U V) (hw : w ∈ zone) (hn : ‖w‖ = 1) :
    LeftLimit U (Limit h k w) := by
  have hf := sol_fixed hw h k
  have he := (s.unique hf.system hw hn).1
  apply hf.left.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  rw [he (Ioo_subset_Ico_self hx)]

lemma response_iff (hw : w ∈ zone) (hn : ‖w‖ = 1) :
    Response w h k z ↔ z = Limit h k w := by
  constructor
  · rintro ⟨A,C,U,V,ho,he,ht⟩
    have s := (system_iff hw (kernels hw hn ho)).mp he
    exact tendsto_nhds_unique ht (s.left hw hn)
  rintro rfl
  exact response hw hn h k

lemma limit_lin (hw : w ∈ zone) (hn : ‖w‖ = 1) (h k : ℂ) :
    Limit h k w = h*Limit 1 0 w + k*Limit 0 1 w := by
  have s := sol_fixed hw 1 0
  have t := sol_fixed hw 0 1
  have ha := s.system.lin t.system hw h k
  simp only [mul_one,mul_zero,add_zero,zero_add] at ha
  apply tendsto_nhds_unique (ha.left hw hn)
  apply ((s.left.const_mul h).add (t.left.const_mul k)).congr'
  refine Eventually.of_forall fun x => ?_
  simp only [combine,Arc.add_apply,Arc.smul_apply]
  ring

lemma selected (hw : w ∈ zone) (hn : ‖w‖ = 1) (h k : ℂ) :
    Classical.epsilon (Response w h k) = Limit h k w := by
  apply (response_iff hw hn).mp
  exact Classical.epsilon_spec ⟨_,response hw hn h k⟩

lemma ell₁_eq (hp : |p| ≤ 1) : ell₁ p = Limit 1 0 (arc p) :=
  selected (arc_zone hp) (arc_norm p) _ _
lemma ell₂_eq (hp : |p| ≤ 1) : ell₂ p = Limit 0 1 (arc p) :=
  selected (arc_zone hp) (arc_norm p) _ _

lemma limit_arc (hp : |p| ≤ 1) (h k : ℂ) :
    Limit h k (arc p) = h*ell₁ p + k*ell₂ p := by
  rw [ell₁_eq hp,ell₂_eq hp]
  exact limit_lin (arc_zone hp) (arc_norm p) _ _

lemma arc_solutions (hp : |p| ≤ 1) : ArcSolutions p := by
  refine ⟨fun _ _ _ _ => odd_unique (arc_norm p),fun h k A C U V ho he =>
    ⟨fun _ _ => even_unique (arc_zone hp) (arc_norm p) ho he,?_⟩⟩
  have hw := arc_zone hp
  have hn := arc_norm p
  rw [← limit_arc hp]
  exact ((system_iff hw (kernels hw hn ho)).mp he).left hw hn

lemma response_arc (hp : |p| ≤ 1) (h k z : ℂ) :
    Response (arc p) h k z ↔ z = h*ell₁ p + k*ell₂ p := by
  rw [response_iff (arc_zone hp) (arc_norm p),limit_arc hp]

end EvenFlow
end DelayedHopf
