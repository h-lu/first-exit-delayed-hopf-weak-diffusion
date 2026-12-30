module

public import HopfSolutions.Proof.SweepSupport

/-! Coupled estimates ahead of the two pole neighborhoods. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Sweep

open Passage Tracks Carrier Scaled Modal
open DelayedHopf.Growth hiding amp part
open Segment
open Spectral hiding second

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c ξ : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}

variable {n : ℤ}

open ZeroMode
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

open DelayedHopf.Sweep.Estimates

namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (q : Prepared h)
include q


lemma away_load (ht : t ∈ h.region) (hr : ρ ≤ F.dist a t)
    (he : η ≤ size h .outer i t) (hg : size h .outer i.other t ≤ size h .outer i t) :
    Estimates.measure h t (loading h .outer i t 0) ≤
      awayRate a b ρ C K L H * size h .outer i t := by
  have hp : Atlas.Region a F ρ t .outer := hr
  have hs := h.stage ht hp
  have hh := hs.range.ap
  have hv := amp_le h.level.pos hr
  have hl := h.level.Lpos
  have hd : Estimates.measure h t (rest h .outer i t 0) ≤
      diagonalCost L*amp ρ^2*size h .outer i t := by
    rw [rest,zero_smul,sub_zero]
    apply (diagonal_le hs.base hs.range hs.radius.le h.beta_bound hs.slope le_rfl i).trans
    have := size_nn h ht .outer i
    change diagonalCost L * _ * size h .outer i t ≤ _
    unfold diagonalCost
    gcongr
  have hx := h.ep
  have hk := h.ep.trans_le he
  have hy : Estimates.error h i.other t ≤ (1+changeCost a ρ L)*size h .outer i t := by
    rw [add_mul,one_mul]
    exact (q.raw ht hp i.other).trans
      (add_le_add hg (change_le a L h.level.pos hr h.ep he))
  have hc : 2*L^3*amp (F.dist a t)^2*Estimates.error h i.other t ≤
      2*L^3*amp ρ^2*((1+changeCost a ρ L)*size h .outer i t) :=
    mul_le_mul (by gcongr) hy (error_nn h ht _) (by positivity)
  have hf : forcingCost a b ρ C K L H*η*amp (F.dist a t)^4 ≤
      |forcingCost a b ρ C K L H| *size h .outer i t*amp ρ^4 := by
    have := le_abs_self (forcingCost a b ρ C K L H)
    gcongr
  apply (q.load_size ht hp i 0).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hd hc) (by norm_num : (0:ℝ) ≤ 2)) hf).trans_eq
  unfold awayRate changeCost; ring
end Prepared

namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (q : Prepared h)
include q


lemma away_step (ht : t ∈ h.region) (hr : ρ ≤ F.dist a t)
    (he : η ≤ size h .outer i t) (hg : size h .outer i.other t ≤ size h .outer i t)
    (hy : F.left ≤ y) (hx : y ≤ t.re) :
    Support (fun s => size h .outer i (along t (velocity a i 0) s)) (Icc y t.re) t.re
      (awayRate a b ρ C K L H * size h .outer i t) := by
  have he' : Atlas.Region a F ρ (along t (velocity a i 0) t.re) .outer := by
    rw [along_top]; exact hr
  have hh := Estimates.support h (build h ht i hy) (right_mem_Icc.mpr hx) he' 0
  simp only [along_top,mul_zero,Complex.zero_re,zero_mul,zero_add] at hh
  exact hh.le (q.away_load ht hr he hg)

theorem through (hs : IsCompact S) (hS : S ⊆ h.region) (hr : ∀ t ∈ S, ρ ≤ F.dist a t)
    (hm : 0 ≤ M) (he : η ≤ δ)
    (hf : ∀ t ∈ S, ∀ i, Estimates.error h i t ≤ M*δ ∨ inside a S t i)
    (hz : z ∈ S) (i : Channel) :
    Estimates.error h i z ≤ throughCost a b ρ C K L H M*δ := by
  have hd := h.ep.trans_le he
  have hn := change_nn a ρ L
  have hc := away_nn a b ρ C K H h.level.Lpos
  let B := (M+changeCost a ρ L+1)*δ
  have hb : 0 ≤ B := by unfold B; positivity
  have hb' : η ≤ B := he.trans (le_mul_of_one_le_left hd.le (by linarith))
  have ht (t) (ht : t ∈ S) : t.re ∈ Icc F.left F.right := ⟨(hS ht).1.1,(hS ht).1.2.1⟩
  have hw := coupled (z := z) h.valid hs (Estimates.continuous (p := .outer) h hS hr) ht hb hc
  have hy : size h .outer i z ≤ B*Real.exp ((awayRate a b ρ C K L H+1)*(F.right-F.left)) := by
    refine hw ?_ hz i
    intro t hx j hj hu
    rcases hf t hx j with hl|⟨u,h',hv⟩
    · have hh := (q.corrected_size (hS hx) (show Atlas.Region a F ρ t .outer from hr t hx) j).trans
        (add_le_add hl (change_le a L h.level.pos (hr t hx) h.ep he))
      unfold B at hj
      linarith only [hh,hd,hj]
    have hh := (ht _ (hv _ (left_mem_Icc.mpr h'.le))).1
    rw [(velocity_slope h.valid j 0).re] at hh
    exact ⟨u,h',hv,q.away_step (hS hx) (hr t hx) (hb'.trans hj.le) hu hh h'.le⟩
  have hy' := hy.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left h.slice.width (by positivity))) hb)
  apply (q.raw (hS hz) (show Atlas.Region a F ρ z .outer from hr z hz) i).trans
  apply (add_le_add hy' (change_le a L h.level.pos (hr z hz) h.ep he)).trans_eq
  unfold B throughCost; ring
end Prepared

lemma compact_region (h : Scene a b η χ χ₀ ρ κ C K L H F) : IsCompact h.region :=
  (compact_triangle h.valid F.left F.right).inter_right
    (isClosed_le Complex.continuous_re continuous_const)

namespace Prepared
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (q : Prepared h)
include q


theorem before (hz : z ∈ h.region) (hl : left F ρ z) (i : Channel) :
    Estimates.error h i z ≤ leftCost a b ρ C K L H*η := by
  let S := {t ∈ h.region | t.re ≤ z.re}
  have hs : IsCompact S := (compact_region h).inter_right
    (isClosed_le Complex.continuous_re continuous_const)
  have hr (t) (ht : t ∈ S) : ρ ≤ F.dist a t :=
    far h.size (Or.inl (fun x hx => ht.2.trans (hl x hx)))
  refine q.through hs (fun _ ht => ht.1) hr h.level.Kpos.le le_rfl ?_ ⟨hz,le_rfl⟩ i
  intro t ht j
  rcases ht.1.1.1.eq_or_lt with hx|hx
  · exact Or.inl ((h.start _ ⟨ht.1.1,hx.symm⟩).zero j)
  right
  refine ⟨F.left,hx,fun s hy => ⟨(build h ht.1 j le_rfl).stays hy,?_⟩⟩
  rw [(velocity_slope h.valid j 0).re]
  exact hy.2.trans ht.2

lemma start_upper (hz : z ∈ h.region) (hl : left F ρ z) (hu : upper a F ρ z) :
    size h .upper .direct z ≤ (leftCost a b ρ C K L H + changeCost a ρ L)*η := by
  rw [add_mul]
  exact (q.corrected_size hz (in_upper h.shape h.size hz.1 hu) _).trans
    (add_le_add (q.before hz hl _) (change_le a L h.level.pos (far h.size (Or.inl hl))
      h.ep le_rfl))
end Prepared

end Sweep
end DelayedHopf
