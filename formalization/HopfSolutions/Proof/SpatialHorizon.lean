module

public import HopfSolutions.Proof.SpatialInterior

/-! Placement of the bulk observation interval and short exclusion above the endpoint. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate Classical

namespace DelayedHopf

namespace Spatial

open Peak
variable {a : Data} {b : Setup} {η χ χ₀ c k K B v p ρ s t y z x r l M D w A R T : ℝ}
variable {X Y : Space} {u : Trajectory} {i : Side} {j n : ℤ} {d m : ℕ} {e : Extraction}
variable {P h ε δ C H h₀ h₁ g₀ C₀ C₁ C₅ K₀ K₁ M₀ M₁ D₀ ρ₀ : ℝ}
variable {V : Variations} {J : Covers} {F G : Waves}
variable {f g : Space → ℝ} {S : Set Space}

lemma stamp_mem (he : 0 < η) (hb : b.Valid a h₁) (hw : Placement a b η χ)
    (hh : h ∈ Icc 0 h₁) :
    (stamp a η χ) h ∈ Icc (entry a b η) (finish a b η) := by
  have hm := (stamp_order he a χ).monotone
  exact ⟨hw.start.trans (hm (by linarith only [hb.1,hh.1])),
    (hm (hh.2.trans hb.2.2.1.le)).trans hw.stop⟩

lemma stamp_pos (he : 0 < η) (hb : b.Valid a h₁) (hw : Placement a b η χ) :
    0 < sc a η χ := by
  have hh := hw.pos.trans_le (hw.start.trans
    ((stamp_order he a χ).monotone (by linarith [hb.1] : -b.h₀/2 ≤ 0)))
  simpa only [stamp,mul_zero,add_zero] using hh

def below (a : Data) (u : Trajectory) (ρ t : ℝ) :=
  t ∈ a.window ∧ ∀ s ∈ Icc 0 t, observe .peak u s < ρ

lemma short (ha : a.Valid) (hb : b.Valid a h₁) (hl : ClockExists a)
    (hs : SignalBounds a b χ₀ d) (hw : PeakWindow a b χ₀)
    (hr : √a.p < ρ) (hk : 0 < K) :
    Uniform a χ₀ fun η χ u => below a u ρ (sc a η χ+eps η*(L η/(2*a.p)+K)) := by
  obtain ⟨_,B,_,_,hs⟩ := hs
  filter_upwards [eta_small,placement ha hb hl χ₀,hs,
    hw.2 (K+B) ((ρ-√a.p)/2) (half_pos (sub_pos.mpr hr))] with
      η he h₀ h₁' h₂ χ hc u hu
  obtain ⟨_,_,_,_,hm,_,_⟩ := h₁' _ hc _ hu
  obtain ⟨hh,hp⟩ := h₂ _ hc _ hu
  have he' := eps_pos he.1
  have h₃ := stamp_pos he.1 hb (h₀ _ hc)
  have h₄ := ha.p_pos
  have h₅ := zero_lt_one.trans_le he.2.2.1
  have h₆ : sc a η χ+eps η*(L η/(2*a.p)+K) ≤ last a b η χ u (K+B) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hm]) he'.le)
  refine ⟨⟨(neg_nonpos.mpr ha.T_pos.le).trans (by positivity),h₆.trans hh.2⟩,fun s ht => ?_⟩
  exact (hp s ⟨ht.1,ht.2.trans h₆⟩).trans_lt (by linarith only [hr])

end Spatial
end DelayedHopf
