module

public import HopfSolutions.Proof.EnergyForm

/-! Local energy and its first variation on continuous paths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace DampingEnergy

open Heat


def action (γ : ℝ) (u y v d : ℂ) := dot u v + γ*dot y d

def changeRate (δ x γ : ℝ) (u y v d : Profile) :=
  pair δ x u v + γ * pair δ x y d

def level (δ x γ : ℝ) (u y : Profile) :=
  changeRate δ x γ u y u y

variable {δ γ x s : ℝ} {u y : Trajectory} {v d : Profile}

lemma pair_int (δ x : ℝ) (u v : Profile) :
    IntervalIntegrable (fun t => weight δ t * dot (shift x u t) (shift x v t))
      volume 0 period :=
  ((weight_cont _).mul ((shift_cont x u).inner (𝕜 := ℝ) (shift_cont x v))).intervalIntegrable _ _

lemma change_eq (δ x γ : ℝ) (u y v d : Profile) :
    changeRate δ x γ u y v d = ∫ t in (0:ℝ)..period, weight δ t *
      action γ (shift x u t) (shift x y t) (shift x v t) (shift x d t) := by
  unfold changeRate pair
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
    (pair_int _ _ _ _) ((pair_int _ _ _ _).const_mul γ)]
  exact intervalIntegral.integral_congr fun _ _ => by unfold action; ring

lemma level_eq (δ x γ : ℝ) (u y : Profile) :
    level δ x γ u y = ∫ t in (0:ℝ)..period, weight δ t *
      density γ (shift x u t) (shift x y t) := by
  simp only [level,change_eq,action,dot,real_inner_self_eq_norm_sq,density]

lemma change_cont (δ x γ : ℝ) (u y v d : Profile) :
    Continuous fun t => weight δ t *
      action γ (shift x u t) (shift x y t) (shift x v t) (shift x d t) := by
  unfold action dot
  exact (weight_cont _).mul (((shift_cont _ _).inner (𝕜 := ℝ) (shift_cont _ _)).add
    (continuous_const.mul ((shift_cont _ _).inner (𝕜 := ℝ) (shift_cont _ _))))

lemma level_cont (δ x γ : ℝ) (u y : Profile) :
    Continuous fun t => weight δ t * density γ (shift x u t) (shift x y t) := by
  unfold density
  fun_prop

lemma change_smul (δ x γ c : ℝ) (u y v d : Profile) :
    changeRate δ x γ u y (c • v) (c • d) = c * changeRate δ x γ u y v d := by
  have hr (u v : Profile) : pair δ x u (c • v) = c * pair δ x u v := by
    rw [pair_symm,pair_smul,pair_symm]
  rw [changeRate,hr,hr,changeRate]
  ring

lemma level_time (hd : 0 < δ) (x γ : ℝ) {A : Set ℝ}
    (hu : ContinuousOn u A) (hy : ContinuousOn y A) :
    ContinuousOn (fun r => level δ x γ (u r) (y r)) A :=
  ((pair_bilin hd x).continuous.comp_continuousOn (hu.prodMk hu)).add
    (continuousOn_const.mul ((pair_bilin hd x).continuous.comp_continuousOn (hy.prodMk hy)))

lemma level_der (hd : 0 < δ) (x γ : ℝ) (hu : HasDerivAt u v s) (hy : HasDerivAt y d s) :
    HasDerivAt (fun r => level δ x γ (u r) (y r))
      (2*changeRate δ x γ (u s) (y s) v d) s := by
  convert (pair_der hd x hu).add ((pair_der hd x hy).const_mul γ) using 1
  · rfl
  unfold changeRate
  ring

@[simp] lemma level_zero (δ x γ : ℝ) : level δ x γ 0 0 = 0 := by
  simp [level_eq,density,shift]

end DampingEnergy
end DelayedHopf
