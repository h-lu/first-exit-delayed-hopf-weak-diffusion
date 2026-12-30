module

public import HopfSolutions.Proof.TaylorCompact

/-! Elementary operations preserving a fixed disk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Taylor

open Growth

variable {r R h C B K x y : ℝ} {n d k m : ℕ} {t z w : ℂ}
variable {f g : ℝ → ℂ} {F G : ℂ → ℂ} {I : Set ℂ} {u v : ℂ → ℝ → ℂ}


lemma Disk.congr (hf : Disk r C f) (h : ∀ x : ℝ, |x| ≤ r → f x = g x) : Disk r C g := by
  obtain ⟨F,ha,he⟩ := hf
  exact ⟨F,ha,fun x hx => (he x hx).trans (h x hx)⟩

lemma disk_const (r : ℝ) (z : ℂ) : Disk r ‖z‖ (fun _ => z) :=
  ⟨fun _ => z,fun _ _ => ⟨analyticAt_const,le_rfl⟩,fun _ _ => rfl⟩

lemma Disk.add (hf : Disk r C f) (hg : Disk r K g) :
    Disk r (C+K) (fun x => f x + g x) := by
  obtain ⟨F,ha,he⟩ := hf
  obtain ⟨G,hb,hf⟩ := hg
  exact ⟨fun z => F z + G z,fun z hz =>
    ⟨(ha z hz).1.add (hb z hz).1,(norm_add_le ..).trans (add_le_add (ha z hz).2 (hb z hz).2)⟩,
    fun x hx => by simp only [he x hx,hf x hx]⟩

lemma Disk.sub (hf : Disk r C f) (hg : Disk r K g) :
    Disk r (C+K) (fun x => f x - g x) := by
  obtain ⟨F,ha,he⟩ := hf
  obtain ⟨G,hb,hf⟩ := hg
  exact ⟨fun z => F z - G z,fun z hz =>
    ⟨(ha z hz).1.sub (hb z hz).1,(norm_sub_le ..).trans (add_le_add (ha z hz).2 (hb z hz).2)⟩,
    fun x hx => by simp only [he x hx,hf x hx]⟩

lemma Disk.mul (hf : Disk r C f) (hg : Disk r K g) :
    Disk r (C*K) (fun x => f x * g x) := by
  obtain ⟨F,ha,he⟩ := hf
  obtain ⟨G,hb,hf⟩ := hg
  refine ⟨fun z => F z * G z,fun z hz =>
    ⟨(ha z hz).1.mul (hb z hz).1,?_⟩,fun x hx => by simp only [he x hx,hf x hx]⟩
  rw [norm_mul]
  exact mul_le_mul (ha z hz).2 (hb z hz).2 (norm_nonneg _) ((norm_nonneg _).trans (ha z hz).2)

lemma Disk.scale (hf : Disk r C f) (z : ℂ) :
    Disk r (‖z‖*C) (fun x => z*f x) := (disk_const _ _).mul hf

lemma Disk.apply (hf : Disk r C f) {φ : ℂ → ℂ}
    (h : ∀ z : ℂ, ‖z‖ ≤ C → AnalyticAt ℂ φ z ∧ ‖φ z‖ ≤ B) :
    Disk r B (fun x => φ (f x)) := by
  obtain ⟨F,ha,he⟩ := hf
  exact ⟨fun z => φ (F z),fun z hz =>
    ⟨(h _ (ha z hz).2).1.comp (f := F) (ha z hz).1,(h _ (ha z hz).2).2⟩,
    fun x hx => congrArg φ (he x hx)⟩

lemma Disk.exp (hf : Disk r C f) :
    Disk r (Real.exp C) (fun x => Complex.exp (f x)) := by
  apply hf.apply (φ := Complex.exp)
  intro z hz
  exact ⟨by fun_prop,by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hz)⟩

lemma Disk.mirror (hf : Disk r C f) :
    Disk r C (fun x => conj (f x)) := by
  obtain ⟨F,ha,he⟩ := hf
  refine ⟨fun z => conj (F (conj z)),fun z hz => ⟨?_,by simpa using
    (ha (conj z) (by simpa)).2⟩,fun x hx => by simp only [Complex.conj_ofReal,he x hx]⟩
  have he := (ha (conj z) (by simpa)).1.eventually_analyticAt
  have hr : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ F (conj w) :=
    (continuous_star.continuousAt (x := z)).tendsto.eventually he
  obtain ⟨S,hS,ho,hz⟩ := mem_nhds_iff.mp hr
  exact DifferentiableOn.analyticOnNhd (fun w hw => (differentiableAt_conj_conj_iff.mpr
    (AnalyticAt.differentiableAt (hS hw))).differentiableWithinAt) ho z hz


lemma Disk.center (hf : Disk R C f) (hR : 0 < R) (hr : r ≤ R/2) :
    Disk r (C/(R/2)*r) (fun x => f x - f 0) := by
  obtain ⟨F,ha,he⟩ := hf
  have h₁ (z : ℂ) (hz : z ∈ Metric.closedBall (0:ℂ) (R/2)) :
      AnalyticAt ℂ F z ∧ ‖deriv F z‖ ≤ C/(R/2) := by
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    refine ⟨(ha z (by linarith)).1,?_⟩
    simpa only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] using
      disk_estimate ha (half_pos hR) (z := z) (by linarith) 1
  refine ⟨fun z => F z-F 0,fun z hz => ⟨(ha z (by linarith)).1.sub analyticAt_const,?_⟩,
    fun x hx => by simp only [he x (by linarith : |x| ≤ R),
      show F 0 = f 0 by simpa using he 0 (by simpa using hR.le)]⟩
  have hk : 0 ≤ C := (norm_nonneg _).trans (ha 0 (by simpa using hR.le)).2
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le (fun w hw => (h₁ w hw).1.differentiableAt)
    (fun w hw => (h₁ w hw).2) (convex_closedBall ..) (Metric.mem_closedBall_self (half_pos hR).le)
    (show z ∈ Metric.closedBall (0:ℂ) (R/2) by simpa using hz.trans hr)
  rw [sub_zero] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hz (by positivity))

lemma Disk.shift (hf : Disk r C (fun x => f x-z)) {φ : ℂ → ℂ}
    (h : ∀ w : ℂ, ‖w-z‖ ≤ C → AnalyticAt ℂ φ w ∧ ‖φ w‖ ≤ B) :
    Disk r B (fun x => φ (f x)) := by
  apply (hf.apply (φ := fun w => φ (w+z)) (B := B) ?_).congr
  · intro x _
    simp
  intro w hw
  obtain ⟨ha,hb⟩ := h (w+z) (by simpa)
  exact ⟨ha.comp (f := fun w => w+z) (by fun_prop),hb⟩

end Taylor
end DelayedHopf
