module

public import HopfSolutions.Proof.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Forward continuation on bounded trajectories using Mathlib Picard–Lindelöf. The time step is uniform on each initial ball. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

open scoped NNReal

namespace Flow


open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x : E} {T U : ℝ} {p q : ℝ → E}

def Segment (f : E → E) (x : E) (T : ℝ) (p : ℝ → E) : Prop :=
  p 0 = x ∧ ∀ t ∈ Icc 0 T, HasDerivAt p (f (p t)) t

def Inward (f : E → E) : Prop :=
  ∀ x T p, Segment f x T p → 0 ≤ T → ‖p T‖ ≤ ‖x‖

lemma Segment.restrict (h : Segment f x T p) (hu : U ≤ T) : Segment f x U p :=
  ⟨h.1,fun t ht => h.2 t ⟨ht.1,ht.2.trans hu⟩⟩

lemma Segment.bound (h : Segment f x T p) (hf : Inward f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖p t‖ ≤ ‖x‖ := hf x t p (h.restrict ht.2) ht.1

lemma patch {p q : ℝ → E} {t : ℝ} (hp : HasDerivAt p x t) (hq : HasDerivAt q x t)
    (h : q t = p t) : HasDerivAt (fun r => if r ≤ t then p r else q r) x t := by
  let F := fun r => if r ≤ t then p r else q r
  have hl : HasDerivWithinAt F x (Iic t) t :=
    hp.hasDerivWithinAt.congr (fun _ hr => ite_eq_left hr) (ite_eq_left le_rfl)
  have hr : HasDerivWithinAt F x (Ici t) t := by
    apply hq.hasDerivWithinAt.congr
    · intro s hs
      rcases (show t ≤ s from hs).eq_or_lt with he|he
      · subst s; simp [F,h]
      · simp [F,he.not_ge]
    · simp [F,h]
  have hu := hl.union hr
  rw [Iic_union_Ici,hasDerivWithinAt_univ] at hu
  exact hu

lemma Segment.extend (h : Segment f x T p) (ht : 0 ≤ T) (hu : 0 ≤ U)
    (h' : Segment f (p T) U q) : ∃ v, Segment f x (T+U) v := by
  let v := fun r => if r ≤ T then p r else q (r-T)
  have hv (r) (hr : r ≤ T) : v r = p r := ite_eq_left hr
  have hq (r) (hr : r ∈ Icc T (T+U)) :
      HasDerivAt (fun s => q (s-T)) (f (q (r-T))) r :=
    (h'.2 _ ⟨sub_nonneg.mpr hr.1,by linarith [hr.2]⟩).comp_sub_const r T
  refine ⟨v,(hv 0 ht).trans h.1,?_⟩
  intro r hr
  rcases lt_trichotomy r T with hlt|he|hgt
  · rw [hv r hlt.le]
    apply (h.2 r ⟨hr.1,hlt.le⟩).congr_of_eventuallyEq
    exact (ge_mem_nhds hlt : ∀ᶠ s in 𝓝 r, s ≤ T).mono hv
  · subst r
    rw [hv T le_rfl]
    have he : q (T-T) = p T := by rw [sub_self,h'.1]
    have hu' := hq T ⟨le_rfl,by linarith⟩
    rw [he] at hu'
    exact patch (h.2 T ⟨ht,le_rfl⟩) hu' he
  · rw [show v r = q (r-T) from ite_eq_right hgt.not_ge]
    apply (hq r ⟨hgt.le,hr.2⟩).congr_of_eventuallyEq
    exact (lt_mem_nhds hgt : ∀ᶠ s in 𝓝 r, T < s).mono (fun _ hs => ite_eq_right hs.not_ge)

variable [ProperSpace E]

lemma lip_ball (hf : ContDiff ℝ 1 f) (B : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (closedBall 0 B) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) B).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨⟨|C|,abs_nonneg _⟩,(convex_closedBall (0:E) B).lipschitzOnWith_of_nnNorm_fderiv_le
    (𝕜 := ℝ) (fun x _ => hf.differentiable (by norm_num) x) ?_⟩
  exact fun x hx => (show ‖fderiv ℝ f x‖ ≤ |C| from (hC x hx).trans (le_abs_self _))

lemma step (hf : ContDiff ℝ 1 f) (B : ℝ) (hB : 0 ≤ B) :
    ∃ δ > (0:ℝ), ∀ x : E, ‖x‖ ≤ B → ∃ p, Segment f x δ p := by
  let R := B+1
  have hR : 0 < R := by unfold R; linarith
  obtain ⟨K,hK⟩ := lip_ball hf R
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  let L := |C|+1
  have hL : 0 < L := by unfold L; positivity
  let d := 1/L
  have hd : 0 < d := by unfold d; positivity
  let t₀ : Icc (-d) d := ⟨0,neg_nonpos.mpr hd.le,hd.le⟩
  have hpic : IsPicardLindelof (fun _ => f) t₀ (0:E) ⟨R,hR.le⟩ ⟨B,hB⟩ ⟨L,hL.le⟩ K := by
    apply IsPicardLindelof.of_time_independent _ hK
    · change L * max (d-0) (0 - -d) ≤ R-B
      rw [sub_zero,sub_neg_eq_add,zero_add,max_self,show L*d=1 by unfold d; field_simp]
      unfold R
      linarith
    · intro x hx
      exact (hC x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨d/2,half_pos hd,fun x hx => ?_⟩
  obtain ⟨p,hp,he⟩ := hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (x := x) (by rw [mem_closedBall,dist_zero_right]; exact hx)
  refine ⟨p,hp,fun t ht => ?_⟩
  have ht' : t ∈ Ioo (-d) d := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact (he _ (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)

lemma segment_exists (hf : ContDiff ℝ 1 f) (hi : Inward f) (x : E) (T : ℝ) :
    ∃ p, Segment f x T p := by
  obtain ⟨d,hd,h⟩ := step hf ‖x‖ (norm_nonneg _)
  have h' (n : ℕ) : ∃ p, Segment f x (n*d) p := by
    induction n with
    | zero =>
      obtain ⟨p,hp⟩ := h x le_rfl
      exact ⟨p,hp.restrict (by simp [hd.le])⟩
    | succ n ih =>
      obtain ⟨p,hp⟩ := ih
      have hnd : 0 ≤ (n:ℝ)*d := by positivity
      obtain ⟨q,hq⟩ := h _ (hi _ _ _ hp hnd)
      rw [Nat.cast_succ,add_mul,one_mul]
      exact hp.extend hnd hd.le hq
  obtain ⟨n,hn⟩ := exists_nat_gt (T/d)
  obtain ⟨p,hp⟩ := h' n
  exact ⟨p,hp.restrict ((div_lt_iff₀ hd).mp hn).le⟩

end Flow
end DelayedHopf
