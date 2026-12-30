module

public import HopfSolutions.Proof.ZeroRegular

/-! A single regular-region estimate with general inflow data for either component. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace ZeroMode

open Passage Tracks Spectral Carrier Scaled Modal Segment
open DelayedHopf.Growth hiding amp part

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}
variable {J : Jet} {P Q : Field.Packet} {f g : Field.Series}
variable {G : Trace} {U V : ℂ → Jet} {S : Set ℂ}

open Estimates

def throughCost (a : Data) (b : Setup) (ρ C K L H M : ℝ) :=
  (M+changeCost a ρ L+1)*Real.exp ((awayRate a b ρ C K L H+1)*Passage.span a) +
    changeCost a ρ L

lemma through_pos (a : Data) (b : Setup) (ρ C K L H : ℝ) (hm : 0 ≤ M) :
    0 < throughCost a b ρ C K L H M := by
  have := change_nn a ρ L
  unfold throughCost
  positivity

def inside (a : Data) (S : Set ℂ) (t : ℂ) (i : Channel) :=
  ∃ u < t.re, ∀ s ∈ Icc u t.re, along t (velocity a i 0) s ∈ S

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

end ZeroMode
end DelayedHopf
