module

public import HopfSolutions.Proof.Margins

/-! One geometric bound for the near and the regular branches of (4.1). -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Passage


variable {a : Data} {b : Setup} {B η χ χ₀ : ℝ} {F : Frame} {X : Space}

def pole (a : Data) (b : Setup) (η : ℝ) (F : Frame) :=
  F.right - (a.Y - b.Kstar*η)/a.p

structure Shape (a : Data) (b : Setup) (η B : ℝ) (F : Frame) : Prop where
  margins : Margins a b.h₀ b.g₀
  pos : 0 < η
  scale : 1 < b.Kstar
  small : b.Kstar * η < min 1 (a.Y / 4)
  left : |F.left| ≤ B
  early : F.left ≤ tStar a η - b.h₀
  lower : b.h₀ ≤ pole a b η F - F.left
  upper : pole a b η F - F.left < min 2 (a.Y / 8)
  center : ∀ T, F.center = some T → T = pole a b η F

lemma shape (hm : Margins a b.h₀ b.g₀) (hk : 1 < b.Kstar)
    (hp : 0 < η) (he : b.Kstar * η < min 1 (a.Y/4))
    (ht : IsLeast (times a η) (tStar a η)) (hb : |tStar a η| ≤ B)
    (hd : |η * gammaShift a χ * L η| < b.g₀) (X : Space) :
    Shape a b η (B+1) (frame a b η χ X) := by
  have hg := hm.pos
  have hh := hm.left
  have hn := lt_min_iff.mp hm.narrow
  have hu := abs_le.mp hb
  have hv := abs_lt.mp hd
  have hy := hm.valid.Y_pos
  unfold frame
  split
  next hx =>
    obtain ⟨hf,hs⟩ := (Clock.sublevel_iff ..).mp hx
    have hl := Clock.gap_nonneg ht hf
    unfold gap at hl hs
    refine ⟨hm,hp,hk,he,?_,?_,?_,?_,?_⟩
    · apply abs_le.mpr
      dsimp [xi]
      constructor <;> linarith
    · dsimp [xi]; linarith
    · dsimp [pole,xf,xi,shifted]; linarith
    · dsimp [pole,xf,xi,shifted]; exact lt_min (by linarith) (by linarith)
    · intro T hT
      dsimp [pole,xf] at *
      rw [Option.some.inj hT,add_sub_cancel_right]
  next =>
    refine ⟨hm,hp,hk,he,?_,le_rfl,?_,?_,?_⟩
    · apply abs_le.mpr
      dsimp; constructor <;> linarith
    · dsimp [pole]; linarith
    · dsimp [pole]; exact lt_min (by linarith) (by linarith)
    · intro T hT; cases hT

theorem shapes (hm : Margins a b.h₀ b.g₀) (hk : 1 < b.Kstar) (χ₀ : ℝ) :
    ∃ B > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ χ : ℝ, |χ| ≤ χ₀ → ∀ X,
      Shape a b η B (frame a b η χ X) := by
  obtain ⟨B,hB,h⟩ := hm.lattice.2.1
  have ht : Tendsto (fun η : ℝ => b.Kstar * η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using eta_tendsto.const_mul b.Kstar
  refine ⟨B+1,by positivity,?_⟩
  filter_upwards [h,eta_small,shift_small a χ₀ hm.pos,ht.eventually
    (gt_mem_nhds (lt_min zero_lt_one (by have := hm.valid.Y_pos; positivity : 0 < a.Y/4)))]
    with η hs he hd hu χ hχ
  exact shape hm hk he.1 hu hs.2.1 hs.2.2.1 (hd χ hχ)

lemma near_transport {u : Trajectory} {G : Trace} {U : ℂ → Jet}
    (h : let F := frame a b η χ X
         TransportOn a b η χ X u F.left F.right (F.rad b η) G U)
    (hx : X ∈ sublevel a η b.g₀) : Transport a b η χ X u G U := by
  rw [frame,ite_eq_left hx] at h
  exact h

end Passage
end DelayedHopf
