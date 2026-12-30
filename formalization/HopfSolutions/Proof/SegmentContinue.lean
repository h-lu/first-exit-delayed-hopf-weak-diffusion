module

public import HopfSolutions.Proof.SegmentComparison

/-! Improvement of the provisional estimate and the first contact argument on one segment. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Segment

open Passage Tracks Spectral Carrier Scaled Modal
open DelayedHopf.Growth hiding amp

variable {a : Data} {b : Setup} {η χ χ₀ ρ r R K B C H δ ε κ w x y s u L M N : ℝ}
variable {t z c : ℂ} {F : Frame} {I : Set ℝ} {i : Channel} {j : Side} {p : Patch}
variable {X : Space} {A : Waves} {W : Space → Factors} {v : Quad} {m d : ℕ}

lemma dist_cont (a : Data) (F : Frame) : Continuous (F.dist a) := by
  unfold Frame.dist
  cases F.center <;> dsimp <;> fun_prop

lemma contact {f : ℝ → ℝ} (hxy : x ≤ y) (hc : ContinuousOn f (Icc x y))
    (hx : f x < 0)
    (ht : ∀ t ∈ Icc x y, (∀ s ∈ Icc x t, f s ≤ 0) → f t < 0) : f y < 0 := by
  by_contra! hy
  have hm := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le (continuousOn_const (c := 0)) hc) (fun _ hw => hw.1)
  obtain ⟨t,⟨hw,hp⟩,hle⟩ := hm.exists_isMinOn ⟨y,⟨hxy,le_rfl⟩,hy⟩ continuous_id.continuousOn
  apply hp.not_gt
  apply ht t hw
  intro s hs
  by_contra! he
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc hs.1
    (hc.mono (Icc_subset_Icc le_rfl (hs.2.trans hw.2))) (show 0 ∈ Icc (f x) (f s) from
      ⟨hx.le,he.le⟩)
  have hv : t ≤ u := hle (show u ∈ {w | w ∈ Icc x y ∧ 0 ≤ f w} from
    ⟨⟨hu.1,hu.2.trans (hs.2.trans hw.2)⟩,hu'.ge⟩)
  have : s = u := le_antisymm (hs.2.trans hv) hu.2
  exact he.ne' (this ▸ hu')

def clearance (M : ℝ) := 2/((1/(4*M+1))^2)^2

lemma improve (hs : Shape a b η B F) (hz : z ∈ triangle a F.left F.right)
    (hm : 0 ≤ M) (hk : clearance M ≤ b.Kstar) :
    4*(M*improved η (F.dist a z)) < provisional η (F.dist a z) := by
  have hr := hs.dist_pos hz
  have he := hs.pos
  have hv : 0 < 1/(4*M+1) := by positivity
  have ht := Atlas.small_ratio hs hz (sq_pos_of_pos hv) hk
  have hf : fraction η (F.dist a z) ≤ 1/(4*M+1) :=
    Real.sqrt_le_iff.mpr ⟨hv.le,ht⟩
  have hh : η ≤ F.dist a z := by
    have h₁ : 1/(4*M+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h₂ := ht.trans (pow_le_one₀ hv.le h₁)
    exact (div_le_one hr).mp (by simpa using h₂)
  have hg : Range η (F.dist a z) := ⟨he,hh,dist_cap ..⟩
  have hd := (mul_le_mul_of_nonneg_left hf (show 0 ≤ 4*M by positivity)).trans_lt
    (show 4*M*(1/(4*M+1)) < 1 by field_simp; linarith)
  have hq := mul_pos (pow_pos hg.fp 3) hg.ap
  rw [hg.improve]
  linarith only [mul_lt_mul_of_pos_right hd (show 0 < provisional η (F.dist a z) from hq)]

namespace Piece
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (g : Piece h z p x y)
include g

lemma continuous : ContinuousOn (fun s => Radial.quantity b η F (h.Y z p) s -
    provisional η (F.dist a (along z 1 s))) (Icc x y) := by
  apply ContinuousOn.sub
  · apply total_cont (Y₀ := h.Y z p) (rad_cont ..).continuousOn
    intro s hs i j d hd
    exact (g.evolve hs i j d hd).continuousWithinAt
  have hv : ContinuousOn (fun s => F.dist a (along z 1 s)) (Icc x y) :=
    (dist_cont a F).comp_continuousOn (by unfold along; fun_prop)
  have hr (s) (hs : s ∈ Icc x y) := (h.range (g.route.triangle_at hs)).rp
  exact (((continuousOn_const.div hv (fun s hs => (hr s hs).ne')).sqrt.sqrt).pow 3).mul
    (hv.sqrt.inv₀ (fun s hs => (Real.sqrt_pos.mpr (hr s hs)).ne'))
end Piece


def requirement (a : Data) (b : Setup) (H M : ℝ) :=
  max (clearance M) (clearance (cost a b H M))

namespace Piece
variable {h : Scene a b η χ χ₀ ρ κ C K L H F}
variable (g : Piece h z p x y)
include g

theorem close (hxy : x ≤ y) (hm : 0 ≤ M) (hk : requirement a b H M ≤ b.Kstar)
    (hx : Each (bigDegree b η) (F.rad b η x) (h.Y z p x) (M*η)) :
    Each (bigDegree b η) (F.rad b η y) (h.Y z p y)
      (cost a b H M * improved η (F.dist a (along z 1 y))) := by
  have hh := max_le_iff.mp hk
  have hb : Radial.quantity b η F (h.Y z p) x - provisional η (F.dist a (along z 1 x)) < 0 := by
    have ht := g.route.triangle_at (left_mem_Icc.mpr hxy)
    have hu := (h.range ht).lower
    exact sub_neg.mpr (((total_bound hx).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu hm) (by norm_num))).trans_lt (improve h.shape ht hm hh.1))
  have hv (s) (hs : s ∈ Icc x y) (hw : Radial.quantity b η F (h.Y z p) s -
      provisional η (F.dist a (along z 1 s)) ≤ 0) :
      Each (bigDegree b η) (F.rad b η s) (h.Y z p s)
        (provisional η (F.dist a (along z 1 s))) :=
    Each.mono ((poly (g.route.Rpos hs).le _).entry _) (sub_nonpos.mp hw)
  apply g.sharp hxy _ hm hx
  intro s hs
  apply hv s hs
  apply le_of_lt
  apply contact hs.1 (g.continuous.mono (Icc_subset_Icc le_rfl hs.2)) hb
  intro t ht hu
  have ht' := ht.2.trans hs.2
  have hh' := (g.cut ht').sharp ht.1
    (fun l hl => hv l ⟨hl.1,hl.2.trans ht'⟩ (hu l hl)) hm hx
  exact sub_neg.mpr ((total_bound hh').trans_lt
    (improve h.shape (g.route.triangle_at ⟨ht.1,ht'⟩) (cost_pos a b H hm).le hh.2))
end Piece
end Segment
end DelayedHopf
