module

public import HopfSolutions.Proof.EntireApprox
public import HopfSolutions.Proof.Route

/-! Complex segment primitives and estimates for uniform approximation up to the closed boundary. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Contour


variable {S : Set ℂ} {a z d : ℂ} {l r : ℝ} {f g : ℂ → ℂ}

def walk (z d : ℂ) (t : ℝ) := z-(t:ℂ)*d

def piece (z d : ℂ) (l : ℝ) (f : ℂ → ℂ) :=
  ∫ t in (0:ℝ)..l, d*f (walk z d t)

def primitive (a : ℂ) (f : ℂ → ℂ) (z : ℂ) := piece z (z-a) 1 f

lemma walk_mem (hs : Convex ℝ S) (ha : a ∈ S) (hz : z ∈ S) (t : ℝ) (ht : t ∈ Icc 0 1) :
    walk z (z-a) t ∈ S := by
  have hh := hs hz ha (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel (1:ℝ) t)
  convert hh using 1
  rw [walk,Complex.real_smul,Complex.real_smul]
  push_cast
  ring

lemma piece_integrable (hl : 0 ≤ l) (hf : ContinuousOn f S)
    (hw : ∀ t ∈ Icc 0 l, walk z d t ∈ S) :
    IntervalIntegrable (fun t => d*f (walk z d t)) volume 0 l := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hl]
  exact continuousOn_const.mul (hf.comp (by unfold walk; fun_prop) (fun t ht => hw t ht))

lemma piece_error (hl : 0 ≤ l) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hw : ∀ t ∈ Icc 0 l, walk z d t ∈ S) (h : ∀ x ∈ S, ‖f x-g x‖ ≤ r) :
    ‖piece z d l f - piece z d l g‖ ≤ ‖d‖ * r * l := by
  rw [piece,piece,← intervalIntegral.integral_sub
    (piece_integrable hl hf hw) (piece_integrable hl hg hw)]
  have he : |l-0| = l := by rw [sub_zero,abs_of_nonneg hl]
  conv_rhs => rhs; rw [← he]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [uIoc_of_le hl] at ht
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (h _ (hw t ⟨ht.1.le,ht.2⟩)) (norm_nonneg _)

lemma piece_entire (z d : ℂ) (l : ℝ) (hf : Differentiable ℂ f)
    (hg : ∀ x, HasDerivAt g (f x) x) :
    piece z d l f = g z - g (walk z d l) := by
  have ht (t : ℝ) : HasDerivAt (fun u => -g (walk z d u)) (d*f (walk z d t)) t := by
    have hd : HasDerivAt (walk z d) (-d) t := by
      simpa only [Complex.ofReal_one,one_mul] using!
        (((hasDerivAt_id' t).ofReal_comp.mul_const d).const_sub z)
    simpa only [smul_eq_mul,neg_mul,neg_neg] using! ((hg _).scomp t hd).neg
  have hi : Continuous (fun t => d*f (walk z d t)) := by
    have := hf.continuous
    unfold walk
    fun_prop
  rw [piece,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ht t)
    (hi.intervalIntegrable ..),show walk z d 0=z by simp [walk]]
  ring

lemma primitive_entire (a : ℂ) (hf : Differentiable ℂ f) :
    Differentiable ℂ (primitive a f) ∧
    ∀ z d l, piece z d l f = primitive a f z - primitive a f (walk z d l) := by
  obtain ⟨g,hg⟩ := hf.isExactOn_univ
  have hu (x : ℂ) : HasDerivAt g (f x) x := hg x (mem_univ x)
  have hp (z : ℂ) : primitive a f z = g z - g a := by
    rw [primitive,piece_entire z _ _ hf hu,show walk z (z-a) 1 = a by simp [walk]]
  constructor
  · rw [show primitive a f = (fun z => g z - g a) from funext hp]
    exact (show Differentiable ℂ g from fun x => (hu x).differentiableAt).sub_const _
  · intro z d l
    rw [hp,hp,piece_entire _ _ _ hf hu]
    ring

lemma approx_primitive (hf : Approximable S f) (hc : IsCompact S) (hs : Convex ℝ S)
    (ha : a ∈ S) : Approximable S (primitive a f) := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn
    (show ContinuousOn (fun z => z-a) S by fun_prop)
  intro ε hε
  obtain ⟨g,hg,h⟩ := hf (ε/(1+|M|)) (by positivity)
  refine ⟨primitive a g,(primitive_entire a hg).1,fun z hz => ?_⟩
  apply (piece_error zero_le_one hf.continuousOn hg.continuous.continuousOn
    (walk_mem hs ha hz) h).trans
  rw [mul_one,mul_div_assoc']
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right
    ((hM z hz).trans (le_abs_self _)) hε.le,hε]


lemma piece_primitive (hf : Approximable S f) (hs : Convex ℝ S)
    (ha : a ∈ S) (hl : 0 ≤ l) (hw : ∀ t ∈ Icc 0 l, walk z d t ∈ S) :
    piece z d l f = primitive a f z - primitive a f (walk z d l) := by
  let w := walk z d l
  have hz : z ∈ S := by simpa [walk] using hw 0 ⟨le_rfl,hl⟩
  have he : w ∈ S := hw _ ⟨hl,le_rfl⟩
  let x := piece z d l f
  let y := primitive a f z - primitive a f w
  let K := ‖d‖*l + ‖z-a‖ + ‖w-a‖
  have hk : 0 ≤ K := by unfold K; positivity
  change x=y
  by_contra h
  have hh := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  let r := ‖x-y‖/(1+K)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨v,hv,hg⟩ := hf r hr
  have hp := piece_error hl hf.continuousOn hv.continuous.continuousOn hw hg
  have hu := piece_error zero_le_one hf.continuousOn hv.continuous.continuousOn
    (walk_mem hs ha hz) hg
  have ht := piece_error zero_le_one hf.continuousOn hv.continuous.continuousOn
    (walk_mem hs ha he) hg
  have hi : ‖x-y‖ ≤ K*r := by
    rw [show x-y = piece z d l f - piece z d l v -
      ((piece z (z-a) 1 f-piece z (z-a) 1 v) -
       (piece w (w-a) 1 f-piece w (w-a) 1 v)) by
        rw [(primitive_entire a hv).2]
        unfold x y primitive w
        ring]
    apply (norm_sub_le ..).trans
    apply (add_le_add hp ((norm_sub_le ..).trans (add_le_add hu ht))).trans_eq
    unfold K; ring
  have ht' : r*(1+K) = ‖x-y‖ := div_mul_cancel₀ _ (by positivity)
  linarith only [hi,ht',hr]

@[simp] lemma primitive_zero (a : ℂ) (f : ℂ → ℂ) : primitive a f a = 0 := by
  simp [primitive,piece]

lemma piece_mul (z d : ℂ) (l : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    piece z d l (fun w => c*f w) = c*piece z d l f := by
  simp only [piece,mul_left_comm d c,intervalIntegral.integral_const_mul]

end Contour
end DelayedHopf
