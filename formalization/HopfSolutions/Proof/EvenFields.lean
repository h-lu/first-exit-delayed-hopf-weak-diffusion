module

public import HopfSolutions.Proof.EvenInverse

/-! The rescaled zero mode and the two regular fields as a single Banach-valued function. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace EvenFlow

open Arc


abbrev Values := ℂ × Modes × Modes
abbrev Fields := ℝ → Values

def component (a : Fields) : Side → Spectrum
  | .plus => fun x => fWeight x • ((a x).1 • atom 0) + (a x).2.1
  | .minus => fun x => (a x).2.2

def Shapes (a : Fields) :=
  ∀ x ∈ Span, Shape 0 (a x).2.1 ∧ (a x).2.1 0 = 0 ∧ Shape 0 (a x).2.2

def Size (D : ℝ) (a : Fields) := ∀ x ∈ Span, ‖a x‖ ≤ D*W x

variable {a b : Fields} {D x : ℝ}

lemma values_norm {u : Values} {B : ℝ} :
    ‖u‖ ≤ B ↔ ‖u.1‖ ≤ B ∧ ‖u.2.1‖ ≤ B ∧ ‖u.2.2‖ ≤ B := by
  rw [Prod.norm_def,max_le_iff,Prod.norm_def,max_le_iff]

lemma component_cont (ha : ContinuousOn a Span) (i : Side) :
    ContinuousOn (component a i) Below := by
  have hc := ha.mono Ico_subset_Icc_self
  cases i
  · have hf : ContinuousOn fWeight Below := fun _ hx => (fWeight_cont hx.2).continuousWithinAt
    exact (hf.smul (hc.fst.smul (continuousOn_const (c := atom 0)))).add hc.snd.fst
  exact hc.snd.snd

lemma real_scale (t : ℝ) (u : Modes) : t • u = (t:ℂ) • u := by
  apply Arc.ext; intro n; rw [rsmul_apply,smul_apply]

lemma component_shape (hs : Shapes a) (i : Side) (hx : x ∈ Below) :
    Shape 0 (component a i x) := by
  have h := hs x (Ico_subset_Icc_self hx)
  cases i
  · simp only [component,real_scale]
    exact ((atom_shape.scale _).scale _).add h.1
  exact h.2.2

lemma component_center (hs : Shapes a) (hx : x ∈ Span) :
    component a .plus x 0 = fWeight x • (a x).1 := by
  rw [component,add_apply,(hs x hx).2.1,add_zero,rsmul_apply,smul_apply,
    atom_apply,ite_eq_left rfl,mul_one,Complex.real_smul]

lemma component_off (hs : Shapes a) (hx : x ∈ Span) :
    off (component a .plus x) = (a x).2.1 := by
  simp only [component,real_scale,map_add,map_smul,map_smul,off_zero,smul_zero,smul_zero,zero_add]
  have he := center_off (a x).2.1
  rwa [center_eq,(hs x hx).2.1,zero_smul,zero_add] at he

lemma component_sub (a b : Fields) (i : Side) : component (a-b) i = component a i-component b i := by
  funext x
  cases i
  · simp only [component,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,sub_smul,smul_sub]
    abel
  rfl

lemma Size.component (h : Size D a) (hD : 0 ≤ D) (i : Side) :
    Sized (2*D) (component a i) := by
  intro x hx
  obtain ⟨hy,hu,hv⟩ := values_norm.mp (h x (Ico_subset_Icc_self hx))
  have hn := mul_nonneg hD (W_pos x).le
  have h₁ := le_mul_of_one_le_right hn (one_fWeight hx)
  cases i
  · rw [EvenFlow.component]
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,atom_norm,mul_one,Real.norm_of_nonneg (fWeight_nn hx.2.le)]
    linarith only [mul_le_mul_of_nonneg_left hy (fWeight_nn hx.2.le),hu,h₁]
  exact hv.trans (by linarith only [h₁,hn])

lemma size_exists (ha : ContinuousOn a Span) : ∃ D ≥ 0, Size D a := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  refine ⟨|D|,abs_nonneg _,fun x hx => ?_⟩
  exact ((hD x hx).trans (le_abs_self _)).trans (le_mul_of_one_le_right
    (abs_nonneg _) (W_one hx))

lemma component_input (ha : ContinuousOn a Span) (i : Side) : Input (component a i) := by
  obtain ⟨D,hD,h⟩ := size_exists ha
  exact (h.component hD i).input (by positivity) (component_cont ha i)

end EvenFlow
end DelayedHopf
