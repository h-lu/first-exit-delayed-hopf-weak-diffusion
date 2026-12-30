module

public import HopfSolutions.Proof.MobileLift

/-! Lifting a holomorphic time family through a common spatial disk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Mobile

open Taylor Metric

variable {a : Data} {b : Setup} {η χ χ₀ B K M A C H s t₀ r R x y ε δ κ ρ : ℝ}
variable {z w c t : ℂ} {φ ψ : ℂ → ℂ} {f g : ℝ → ℂ} {u v : ℂ → ℝ → ℂ}
variable {S : Set ℂ} {m n d : ℕ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {L : Waves} {W : Space → Factors} {V : Quad} {F : Frame}

structure Family (S : Set ℂ) (R K : ℝ) (u : ℂ → ℝ → ℂ) : Prop where
  pos : 0 < R
  opened : IsOpen S
  disk : ∀ s ∈ S, Disk R K (u s)
  analytic : ∀ x : ℝ, |x| ≤ R → DifferentiableOn ℂ (fun s => u s x) S

namespace Family
variable (h : Family S R K u)
include h

lemma next : Family S (R/8) (K/(R/2)) (fun s => deriv (u s)) := by
  have hr := h.pos
  refine ⟨by positivity,h.opened,fun s hs =>
    ((h.disk s hs).deriv_bound hr).mono (by linarith) le_rfl,?_⟩
  intro x hx
  apply (Taylor.quotient_limit hr h.disk hx).differentiableOn _ h.opened
  have ht : Tendsto (fun y : ℝ => |y|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_abs.continuousWithinAt (x := (0:ℝ)) (s := {(0:ℝ)}ᶜ)).tendsto
  filter_upwards [ht.eventually_le_const (half_pos hr)] with y hy
  have hm : |x+y| ≤ R := (abs_add_le ..).trans (by linarith)
  exact ((h.analytic _ hm).sub (h.analytic x (by linarith))).const_mul _

lemma coeff (n : ℕ) : AnalyticOnNhd ℂ (fun t => coef (u t) n) S := by
  suffices DifferentiableOn ℂ (fun t => iteratedDeriv n (u t) 0) S from
    (this.div_const (n.factorial:ℂ)).analyticOnNhd h.opened
  induction n generalizing u R K with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact h.analytic _ (by simpa using h.pos.le)
  | succ n ih =>
    simp only [iteratedDeriv_succ']
    exact ih h.next

lemma along (hψ : AnalyticAt ℂ ψ z) (hφ : AnalyticAt ℂ φ z)
    (ht : ψ z ∈ S) (hz : ‖φ z‖ < R) :
    AnalyticAt ℂ (fun w => ext (u (ψ w)) (φ w)) z := by
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  obtain ⟨T,hT,ho,hm⟩ := _root_.mem_nhds_iff.mp
    (hψ.eventually_analyticAt.and (hφ.eventually_analyticAt.and
      ((hψ.continuousAt.eventually (h.opened.mem_nhds ht)).and
        (hφ.continuousAt.norm.eventually (gt_mem_nhds hr)))))
  have hu (n : ℕ) : DifferentiableOn ℂ (fun w => coef (u (ψ w)) n * (φ w)^n) T := by
    intro w hw
    obtain ⟨hs,hf,hy,_⟩ := hT hw
    exact (((h.coeff n _ hy).comp (f := ψ) hs).mul (hf.pow n)).differentiableAt.differentiableWithinAt
  exact (Complex.differentiableOn_tsum_of_summable_norm
    (major_sum ((norm_nonneg _).trans hr.le) hr' K) hu ho (fun n w hw =>
      ext_major (h.disk _ (hT hw).2.2.1) (hT hw).2.2.2.le h.pos n)).analyticOnNhd ho _ hm
end Family


lemma ext_deriv (hr : 0 < R) (hu : ∀ᶠ s in 𝓝 t, Disk R K (u s) ∧ Disk R C (v s) ∧
    ∀ x : ℝ, |x| ≤ R/2 → HasDerivAt (fun w => u w x) (v s x) s)
    (hz : ‖z‖ < R) : HasDerivAt (fun s => ext (u s) z) (ext (v t) z) t := by
  obtain ⟨r,hr',hs⟩ := Metric.mem_nhds_iff.mp hu
  have hm : Motion (ball t r) R K u v := by
    intro s h
    obtain ⟨h₁,h₂,h₃⟩ := hs h
    exact ⟨h₁,fun x hx => ⟨h₃ _ hx,h₂.analytic (by linarith)⟩⟩
  exact hasDerivAt_tsum_of_isPreconnected (g := fun n s => coef (u s) n * z^n)
    (g' := fun n s => coef (v s) n * z^n)
    (major_sum (norm_nonneg z) hz C) isOpen_ball (convex_ball t r).isPreconnected
    (fun n s h => (hm.coefficient hr isOpen_ball h n).mul_const _)
    (fun n s h => ext_major (hs h).2.1 le_rfl hr n) (mem_ball_self hr')
    (ext_sum hu.self_of_nhds.1 hz) (mem_ball_self hr')

lemma disk_coefficient (h : Family S R K u) (hφ : ball (0:ℂ) r ⊆ S)
    (he : ∀ x : ℝ, |x| < r → coef (u x) n = f x) (hs : s < r) :
    Disk s (K/R^n) f :=
  analytic_disk ((h.coeff n).mono hφ) (fun _ hz =>
    (h.disk _ (hφ (mem_ball_zero_iff.mpr hz))).bound h.pos n) he hs

end Mobile
end DelayedHopf
