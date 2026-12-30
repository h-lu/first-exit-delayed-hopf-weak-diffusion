module

public import HopfSolutions.Proof.MobileCore

/-! Analytic outer evaluation and the cost of a second time shift within a chart. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Mobile

open Branch Taylor Carrier DelayedHopf.Field
variable {a : Data} {η χ χ₀ r R K B C H θ δ ε R₀ : ℝ} {t z w e : ℂ}
variable {i : Channel} {j : Side} {Y X : Space} {A : Waves} {W : Space → Factors}
variable {u v h b D : Quad} {y : ℝ} {f g : ℝ → ℂ} {n m : ℕ}
variable {L N : ℝ} {U : ℝ → Quad}

variable {p : Patch} {κ ρ σ : ℝ}
open Outer

lemma along_box (h : Box a η χ W X t R C B)
    (hf : Disk R H (fun x => f x-t)) (hc : H ≤ C) :
    (∀ x : ℝ, |x| ≤ R → onBranch a η (X+(x:Space)) (f x)) ∧
    ∀ j, Disk R B (fun x => extended a W (X+(x:Space)) (f x) .direct j) := by
  obtain ⟨L,hb,he,ha⟩ := h.chart
  obtain ⟨F,hg,hh⟩ := hf
  have ht (z : ℂ) (hz : ‖z‖ ≤ R) : ‖F z+t-t‖ ≤ C := by
    rw [add_sub_cancel_right]
    exact (hg z hz).2.trans hc
  have hv (x : ℝ) (hx : |x| ≤ R) : ‖f x-t‖ ≤ C := by
    dsimp only at hh
    rw [← hh x hx]
    exact (hg x (by simpa)).2.trans hc
  refine ⟨fun x hx => (he x hx _ (hv x hx)).1, fun j =>
    ⟨fun z => L j z (F z+t),fun z hz => ⟨?_,hb z hz _ (ht z hz) j⟩,fun x hx => ?_⟩⟩
  · exact ha (ψ := fun z => F z+t) differentiable_id
      ((hg z hz).1.add analyticAt_const) hz (ht z hz) j
  dsimp
  rw [hh x hx,sub_add_cancel]
  exact (he x hx _ (hv x hx)).2 j

lemma change_box (h : Box a η χ W X t R C B) (hC : 0 < C)
    (hf : Disk R (C/2) (fun x => f x-t)) (hd : Disk R H g) (hc : H ≤ C/4) (j : Side) :
    Disk R (B/(C/4)*H) (fun x => extended a W (X+(x:Space)) (f x+g x) .direct j -
      extended a W (X+(x:Space)) (f x) .direct j) := by
  obtain ⟨L,hb,he,ha⟩ := h.chart
  obtain ⟨F,hg,hh⟩ := hf
  obtain ⟨G,hu,hv⟩ := hd
  have ht (z : ℂ) (hz : ‖z‖ ≤ R) : ‖F z+t-t‖ ≤ C/2 := by
    rw [add_sub_cancel_right]
    exact (hg z hz).2
  have hs (z : ℂ) (hz : ‖z‖ ≤ R) : ‖F z+t+G z-t‖ ≤ C := by
    rw [add_right_comm,add_sub_cancel_right]
    linarith [(hu z hz).2,(hg z hz).2,norm_add_le (F z) (G z)]
  refine ⟨fun z => L j z (F z+t+G z)-L j z (F z+t),fun z hz => ⟨?_,?_⟩,fun x hx => ?_⟩
  · exact (ha (ψ := fun z => F z+t+G z) differentiable_id
      (((hg z hz).1.add analyticAt_const).add (hu z hz).1) hz (hs z hz) j).sub
      (ha (ψ := fun z => F z+t) differentiable_id ((hg z hz).1.add analyticAt_const)
        hz ((ht z hz).trans (half_le_self hC.le)) j)
  · have hi (w) (hw : ‖w-(F z+t)‖ ≤ C/2) : AnalyticAt ℂ (L j z) w ∧ ‖L j z w‖ ≤ B := by
      have h₀ : ‖w-t‖ ≤ C := by linarith [norm_sub_le_norm_sub_add_norm_sub w (F z+t) t,ht z hz]
      exact ⟨ha (φ := fun _ => z) (ψ := id) (differentiable_const _) analyticAt_id hz h₀ j,hb z hz w h₀ j⟩
    have hp := (norm_nonneg _).trans (hb z hz t (by simpa using hC.le) j)
    rw [show C/4=C/2/2 by ring] at hc ⊢
    exact (move hi (half_pos hC) ((hu z hz).2.trans hc)).trans
      (mul_le_mul_of_nonneg_left (hu z hz).2 (by positivity))
  have hx' : ‖(x:ℂ)‖ ≤ R := by simpa
  dsimp
  rw [(he x hx _ (hs x hx')).2,(he x hx _ ((ht x hx').trans (half_le_self hC.le))).2,hh x hx,
    hv x hx,sub_add_cancel]


lemma along_pair (h : PairBox a η χ W X t R C B)
    (hf : Disk R (C/2) (fun x => f x-t)) (hC : 0 < C) (i j) :
    Disk R B (fun x => extended a W (X+(x:Space)) (f x) i j) := by
  cases i
  · exact (along_box h.1 hf (half_le_self hC.le)).2 j
  have hm := (along_box (f := fun x => conj (f x)) h.2
    (by simpa only [map_sub] using hf.mirror) (half_le_self hC.le)).2 j
  exact hm.mirror

lemma change_pair (h : PairBox a η χ W X t R C B) (hC : 0 < C)
    (hf : Disk R (C/2) (fun x => f x-t)) (hd : Disk R H g) (hc : H ≤ C/4) (i j) :
    Disk R (B/(C/4)*H) (fun x => extended a W (X+(x:Space)) (f x+g x) i j -
      extended a W (X+(x:Space)) (f x) i j) := by
  cases i
  · exact change_box h.1 hC hf hd hc j
  apply (change_box (f := fun x => conj (f x)) h.2 hC
    (by simpa only [map_sub] using hf.mirror) hd.mirror hc j).mirror.congr
  intro x _
  simp only [map_sub,extended,Channel.coeff,id_eq,map_add]
end Mobile
end DelayedHopf
